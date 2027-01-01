import Bjerknes.Advection.DeparturePoint
import Bjerknes.Advection.MassCorrection
import Bjerknes.Advection.Update
import Bjerknes.Column.Continuity
import Bjerknes.Column.PressureGradient
import Bjerknes.Dynamics.Pentadiagonal
import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.FixedPoint
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Compare dry steps of OpenIFS with the definitions

Usage: `lake env lean --run step/DryStep.lean VERTICAL STATE STATE...`, where `VERTICAL` is the output of the driver in
`vertical/` for 19 levels, and the states are the restart files after consecutive steps.

A restart file holds the state as spectral coefficients, and grid-point fields that the last step computed from the
state before it, for use in the next step. We compute a whole step from one file and compare it with the next file:
first the terms of the equations at the grid points, then the departure points, then the new state.

Where the definitions of the library can be evaluated on fractions, we evaluate them. The transforms, `levelCorrection`,
the diffusion, and all formulas with a square root, an exponential or a trigonometric function are repeated here or in
`Bjerknes/Numeric/FixedPoint.lean`, with 200 binary digits after the point. Intermediate results are rounded to as many.
The tolerance is not a proved bound for the rounding errors of the Fortran.
-/

open Bjerknes.Numeric Bjerknes.Column Bjerknes.Dynamics Bjerknes.Advection

/-! ### Reading a restart file -/

def levels : Nat := 19
def truncation : Nat := 21
def rows : Nat := 32
def points : Nat := 2 * rows * rows
/-- Number of real and imaginary parts of the coefficients of one field. -/
def spectralSize : Nat := (truncation + 1) * (truncation + 2)
/-- Grid-point fields are stored in blocks of this many points. -/
def blockSize : Nat := 24
/-- Number of grid-point fields: `u`, `v` and the vertical wind, the residuals of the equations for `u`, `v`,
temperature and surface pressure, the two parts of the pressure gradient, and the coordinates of the departure points.
-/
def gridFields : Nat := 12

/-- Big-endian number `i` after the first marker, `skip` bytes later. -/
def number (b : ByteArray) (i : Nat) (skip : Nat := 0) : IO ℚ := do
  let o := 4 + 8 * i + skip
  let w := (List.range 8).foldl (fun (w : UInt64) k => w <<< 8 ||| (b.get! (o + k)).toUInt64) 0
  let some x := ofBits w | throw (.userError "not a number")
  return x

/-- Coefficients `m`, `n` of a field that starts at number `start` and has `stride` levels. -/
def spectralField (b : ByteArray) (start level stride : Nat) : IO (Array (Array Cplx)) := do
  let mut k := 0
  let mut out := #[]
  for m in [0:truncation + 1] do
    let mut row := Array.replicate (truncation + 4) (0 : Cplx)
    for n in [m:truncation + 1] do
      let re ← number b (start + level + stride * k)
      let im ← number b (start + level + stride * (k + 1))
      row := row.set! n ⟨.ofRat re, .ofRat im⟩
      k := k + 2
    out := out.push row
  return out

/-- Grid-point field number `f` at a level. -/
def gridField (b : ByteArray) (f level : Nat) : IO (Array ℚ) :=
  (Array.range points).mapM fun p =>
    number b ((5 * levels + 2) * spectralSize + blockSize * (levels * (gridFields * (p / blockSize) + f) + level)
      + p % blockSize) 4

/-! ### The grid-point terms -/

/-- Largest error allowed, relative to the largest value of the quantity. -/
def tolerance : Float := 1e-13

/-- Round to 200 binary digits after the point, so that fractions stay short. -/
def shorten (x : ℚ) : ℚ := (Fix.ofRat x).raw / Fix.unit

/-- A table whose entries are computed in parallel, 64 at a time. The size `n` must be a multiple of 64. -/
def parallel {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  let tasks := tabulate (n / 64) fun b => Task.spawn fun _ => tabulate 64 fun i => f (64 * b + i)
  (tasks.map Task.get).flatten

/-! ### Departure points

The definitions in `DeparturePoint.lean` and `SphereWind.lean` are about real numbers, so this part repeats their
formulas. The search, the weights and the interpolation are those of the library.
-/

/-- `NFLEVSF`: the number of levels at the top where the extrapolated vertical wind is mixed with the present one. -/
def mixedLevels : Nat := 2

/-- `NLEV_ZALPHA`: the number of arrival levels at the top where the power in `LAITRI_WENO` is two. -/
def specialLevels : Nat := 16

/-- `switch` -/
def share (w w' : ℚ) : ℚ := (1 - (Fix.tanh (.ofRat (-10 ^ 14 * (w * w' + 1 / 10 ^ 14)))).toRat) / 2

/-- What the search and the interpolation need. Angles are in radians. -/
structure Grid where
  /-- Cosine and sine of the longitudes. -/
  wave : Array (Fix × Fix)
  /-- Sine and cosine of the latitudes, from north to south. -/
  sinLat : Array Fix
  cosLat : Array Fix
  /-- The latitudes of the rows from -1 to `rows + 2`; the first two and the last two lie beyond the poles. -/
  latitude : Array ℚ
  /-- Points of a row per radian. -/
  density : ℚ
  /-- `scale` of `rowBefore`. -/
  scale : ℚ
  halfPi : ℚ
  /-- The vertical coordinate: the top, the levels, and the surface. -/
  eta : Array ℚ
  /-- The size of a step of the table for the search in the vertical, and the table. -/
  step : ℚ
  table : Array Nat
  /-- `levelStrength` from level 1 on. -/
  strength : Array ℚ

namespace Grid

/-- `Ah` and `Bh` are the coefficients of the half levels, and `p` is the standard pressure at the levels. -/
def make (t : Transform) (Ah Bh p : Nat → ℚ) : Grid :=
  let half := tabulate (levels + 1) fun k => shorten (Ah k / 101325 + Bh k)
  let eta := tabulate (levels + 2) fun k => if k = 0 then half[0]! else if k = levels + 1 then half[levels]! else
    (half[k - 1]! + half[k]!) / 2
  let cosLat := t.μ.map fun x => Fix.sqrt (1 - x * x)
  let lat (j : Nat) : Fix := Fix.angle t.μ[j]! cosLat[j]!
  let steps := tableSize ((Array.range levels).foldl (fun m i => min m (half[i + 1]! - half[i]!)) 1)
  let step := (eta[levels + 1]! - eta[0]!) / steps
  let first := advance step (eta[·]!) levels 0 1
  -- This is `levelTable`, with the earlier entries kept.
  let table := (Array.range steps).foldl (fun a j => a.push (advance step (eta[·]!) levels (j + 1) a[j]!)) #[first]
  let flat (k : Nat) : Nat := if (Array.range (k + 1)).all fun i => Bh i == 0 then 1 else 0
  { wave := t.wave, sinLat := t.μ, cosLat, eta, step, table
    strength := tabulate levels fun k => shorten <| (flat k + flat (k + 1) : Nat) *
      (5 / 1000 * (1 / 10 + (1 - 1 / 10) * 1 / (1 + (Fix.exp (.ofRat ((1 - p k) / 300))).toRat * 10000)))
    latitude := tabulate (rows + 4) fun j => shorten <| Fix.toRat <|
      if j < 2 then Fix.pi - lat (1 - j) else if j < rows + 2 then lat (j - 2) else -Fix.pi - lat (2 * rows + 1 - j)
    density := shorten (rows / Fix.pi.toRat)
    scale := shorten ((4 * rows + 2) / (4 * Fix.pi.toRat))
    halfPi := shorten (Fix.pi.toRat / 2) }

variable (g : Grid)

/-- `windVector` at point `p`. -/
def vector (p : Nat) (u v : ℚ) : Array Fix :=
  let (c, s) := g.wave[p % (2 * rows)]!
  let m := g.sinLat[p / (2 * rows)]!
  let (u, v) := (Fix.ofRat u, Fix.ofRat v)
  #[-(u * s) - v * c * m, u * c - v * s * m, v * g.cosLat[p / (2 * rows)]!]

/-- The grid points around the point with longitude `l`, latitude `θ` and vertical coordinate `η`. -/
structure Place where
  stencil : Stencil ℚ
  /-- The number of point `i` of row `j` at place `4 * j + i`, and whether the row lies beyond a pole. -/
  points : Array (Nat × Bool)

instance : Inhabited Grid.Place :=
  ⟨⟨⟨0, fun _ => 0, fun _ _ => 0, fun _ => 0⟩, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, false, 0⟩, #[]⟩

def around (power : Nat) (l θ η : ℚ) : Grid.Place :=
  let lat (j : Int) : ℚ := g.latitude[(j + 1).toNat]!
  let row := rowBefore g.scale g.halfPi lat θ
  let above := levelBefore g.step (g.eta[·]!) levels (g.table[·]!) η
  let first := column g.density l
  { -- Some numbers that are not used are computed from levels that do not exist; these read 0.
    stencil := stencilAt levels (g.eta.getD · 0) (fun k => g.strength.getD (k - 1) 0) power
      (fun j => lat (row - 1 + j.val)) (fun _ => (first : ℚ) / g.density) (fun _ => 1 / g.density) θ l η above
    points := tabulate 16 fun k =>
      let r : Int := row - 1 + (k / 4 : Nat)
      let m := mirrorRow rows r
      let i : Int := first - 1 + (k % 4 : Nat)
      let i := if m = r then i else oppositePoint (2 * rows) i
      (((m - 1) * (2 * rows) + i % (2 * rows)).toNat, m != r) }

/-- The same stencil with all weights computed, so that they are not computed again for each field. -/
def Place.store (a : Grid.Place) : Grid.Place :=
  let s := a.stencil
  let three (f : Fin 3 → ℚ) : Fin 3 → ℚ :=
    let t := #[shorten (f 0), shorten (f 1), shorten (f 2)]
    fun i => t[i.val]!
  let four {α : Type} [Inhabited α] (f : Fin 4 → α) : Fin 4 → α :=
    let t := #[f 0, f 1, f 2, f 3]
    fun i => t[i.val]!
  let nine (f : Fin 3 → Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ :=
    let t := #[three (f 0), three (f 1), three (f 2)]
    fun i => t[i.val]!
  { a with stencil := { s with
      w := { dlat := shorten s.w.dlat, dlon := four fun j => shorten (s.w.dlon j)
             clon := four fun j => three (s.w.clon j), clat := three s.w.clat }
      dver := shorten s.dver, plain := nine s.plain, filtered := nine s.filtered
      parts := if s.six then three s.parts else fun _ => 0 } }

/-- The values of a field at these points. Level `k` counts from 1; the weights of the levels 0 and `levels + 1` are
zero. The `sign` is the factor beyond the poles. -/
def Place.values (a : Grid.Place) (field : Nat → Nat → ℚ) (sign : ℚ := 1) : Around ℚ := fun k j i =>
  if k = 0 ∨ levels < k then 0 else
    let (p, beyond) := a.points[4 * j.val + i.val]!
    if beyond then sign * field (k - 1) p else field (k - 1) p

/-- `startPoint`, and two times `departureStep`, for level `k` and point `p`. The fields are the three components of the
extrapolated wind and the vertical one. Half the time step is `h`, the wind at the arrival point is `V` and `w`, the
previous vertical wind there `w'`, and the previous departure point `saved`. -/
def departure (fields : Array (Array (Array ℚ))) (h : ℚ) (k p : Nat) (V : Array Fix) (w w' : ℚ) (saved : ℚ × ℚ × ℚ) :
    ℚ × ℚ × ℚ := Id.run do
  let (c, s) := g.wave[p % (2 * rows)]!
  let z := g.cosLat[p / (2 * rows)]!
  let R := #[z * c, z * s, g.sinLat[p / (2 * rows)]!]
  let arrival := g.eta[k + 1]!
  let clip (x : ℚ) : ℚ := min g.eta[levels]! (max g.eta[1]! x)
  let (l₀, θ₀, η₀) := saved
  let mut (l, θ, η) := (l₀, θ₀, if 0 < w' * w then η₀ else clip (arrival - 2 * h * w))
  for _ in [0:2] do
    let a := g.around 0 l θ η
    let f := tabulate 4 fun i => shorten <| a.stencil.slow <| a.values fun k p => ((fields[k]!)[p]!)[i]!
    let y := tabulate 3 fun i => (radius : Fix) * R[i]! - Fix.ofRat h * (Fix.ofRat f[i]! + V[i]!)
    let a := Fix.angle y[1]! y[0]!
    l := shorten (if a.raw < 0 then a + 2 * Fix.pi else a).toRat
    θ := shorten (Fix.angle y[2]! (Fix.sqrt (y[0]! * y[0]! + y[1]! * y[1]!))).toRat
    η := clip (shorten (arrival - h * (f[3]! + w)))
  return (l, θ, η)

/-- `turnCos` and `turnSin`, for the wind that arrives at point `p` from longitude `l` and latitude `θ`. -/
def turn (p : Nat) (l θ : ℚ) : ℚ × ℚ :=
  let (cA, sA) := g.wave[p % (2 * rows)]!
  let (zA, mA) := (g.cosLat[p / (2 * rows)]!, g.sinLat[p / (2 * rows)]!)
  let (cD, sD) := Fix.cosSin (.ofRat l)
  let (zD, mD) := Fix.cosSin (.ofRat θ)
  let c := cA * cD + sA * sD
  let s := sA * cD - cA * sD
  let d := 1 + (mA * mD + zA * zD * c)
  (shorten ((c + (zA * zD + mA * mD * c)) / d).toRat, shorten ((mD * s - -mA * s) / d).toRat)

end Grid

/-! ### The implicit equations

For one zonal wavenumber these are the equations `SolvesStep` in `SpectralSolve.lean`. OpenIFS solves them with the
eigenvectors of the vertical matrix. Here there are no eigenvectors: vorticity is removed, and the system for divergence
is solved by elimination with matrices. `solution_unique` says when there is only one solution.
-/

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r => by nlinarith [sq_nonneg r]⟩

/-- Complex numbers with rational parts. -/
abbrev Complexℚ := QuadraticAlgebra ℚ (-1) 0

/-- A complex number for each level. -/
abbrev Levels := Array Cplx

def Levels.re (x : Levels) (k : Nat) : ℚ := x[k]!.re.toRat
def Levels.im (x : Levels) (k : Nat) : ℚ := x[k]!.im.toRat

/-- Apply a real linear formula to the real and the imaginary part, for each level. -/
def onParts (f : (Nat → ℚ) → Nat → ℚ) (x : Levels) : Levels :=
  let re := tabulate levels x.re
  let im := tabulate levels x.im
  tabulate levels fun k => ⟨.ofRat (f (re[·]!) k), .ofRat (f (im[·]!) k)⟩

def combine (f : Cplx → Cplx → Cplx) (x y : Levels) : Levels := tabulate levels fun k => f x[k]! y[k]!

/-- The inverse of a matrix, by elimination without exchange of rows. -/
def inverse (A : Array (Array Cplx)) : Array (Array Cplx) := Id.run do
  let n := A.size
  let one : Cplx := ⟨1, 0⟩
  let mut A := A.mapIdx fun i r => r ++ tabulate n fun j => if i = j then one else 0
  for i in [0:n] do
    let d := (A[i]!)[i]!.inv
    let row := A[i]!.map (d * ·)
    A := A.mapIdx fun k r => if k = i then row else
      let c := r[i]!
      r.mapIdx fun j x => if j < i then x else x - c * row[j]!
  return A.map fun r => r.extract n (2 * n)

def apply (A : Array (Array Cplx)) (x : Levels) : Levels :=
  A.map fun r => Id.run do
    let mut s : Cplx := 0
    for j in [0:r.size] do s := s + r[j]! * x[j]!
    return s

/-- The reference state, and the coefficients of the equations. -/
structure Implicit where
  /-- Half the time step. -/
  h : ℚ
  /-- Two times the rotation rate of the earth. -/
  rotation : ℚ
  /-- `siGeopotential` for temperatures and the logarithm of surface pressure, `siTemperature`, `siPressure`. -/
  geopotential : (Nat → ℚ) → ℚ → Nat → ℚ
  temperature : (Nat → ℚ) → Nat → ℚ
  pressure : (Nat → ℚ) → ℚ
  /-- `siMatrix` -/
  matrix : Array (Array Fix)

/-- Solve the equations for zonal wavenumber `m`. The right-hand sides and the results are, for each total wavenumber,
vorticity, divergence, temperature and the logarithm of surface pressure. `ε` are the values of `epsilon m`. -/
def Implicit.solve (I : Implicit) (ε : Nat → ℚ) (m : Nat) (rhs : Nat → Levels × Levels × Levels × Cplx) :
    Array (Levels × Levels × Levels × Cplx) := Id.run do
  let N := truncation
  let a := max m 1
  let f := I.h * I.rotation
  let lap (n : Nat) : ℚ := -(n * (n + 1) : Nat) / (radius ^ 2 : Nat)
  let zero : Levels := tabulate levels fun _ => 0
  let α := tabulate (N + 3) (coriolisAlpha f m)
  let plus := tabulate (N + 3) fun n => if n ≤ N then plusOf f ε n else 0
  let minus := tabulate (N + 3) (minusOf f ε)
  let toQ (x : ℚ) : Complexℚ := ⟨x, 0⟩
  let rot (n : Nat) : Complexℚ := ⟨1, -α[n]!⟩
  let fix (z : Complexℚ) : Cplx := ⟨.ofRat z.re, .ofRat z.im⟩
  let overRot (n : Nat) (x : Levels) : Levels := let c := (fix (rot n)).inv; x.map (c * ·)
  let coupled (x : Array Levels) (n : Nat) : Levels := tabulate levels fun k =>
    ⟨.ofRat (couple a N (minus[·]!) (plus[·]!) (fun n => (x[n]!).re k) n),
      .ofRat (couple a N (minus[·]!) (plus[·]!) (fun n => (x[n]!).im k) n)⟩
  -- `newDivergence`: the right-hand side after the other unknowns are removed.
  let first := tabulate (N + 1) fun n => if n < a then zero else overRot n (rhs n).1
  let y := tabulate (N + 1) fun n => if n < a then zero else
    let (_, RD, RT, Rq) := rhs n
    let c := I.h * lap n
    let G : Levels := tabulate levels fun k =>
      ⟨.ofRat (c * I.geopotential RT.re Rq.re.toRat k), .ofRat (c * I.geopotential RT.im Rq.im.toRat k)⟩
    combine (· + ·) (combine (· - ·) RD G) (coupled first n)
  let mut D := tabulate (N + 1) fun _ => zero
  for b in [a, a + 1] do
    if b ≤ N then
      let J := (N - b) / 2
      let sub (j : Nat) := fix (chainSub rot (fun n => toQ minus[n]!) (b + 2 * j))
      let sup (j : Nat) := fix (chainSup rot (fun n => toQ plus[n]!) (b + 2 * j))
      let mut inverses := #[]
      let mut g := #[]
      for j in [0:J + 1] do
        let n := b + 2 * j
        let d := fix (chainDiag a N rot (fun n => toQ minus[n]!) (fun n => toQ plus[n]!) (fun _ => 0) n)
        let c := Fix.ofRat (I.h ^ 2 * lap n)
        let s := if j = 0 then 0 else sub j * sup (j - 1)
        let P := tabulate levels fun k => tabulate levels fun i =>
          let x : Cplx := ⟨-(c * (I.matrix[k]!)[i]!), 0⟩
          let x := if k = i then x + d else x
          if j = 0 then x else x - s * ((inverses[j - 1]!)[k]!)[i]!
        let Q := inverse P
        g := g.push (apply Q (if j = 0 then y[n]! else combine (fun x z => x - sub j * z) y[n]! g[j - 1]!))
        inverses := inverses.push Q
      let mut x : Levels := g[J]!
      D := D.set! (b + 2 * J) x
      for i in [0:J] do
        let j := J - 1 - i
        let w := apply inverses[j]! x
        x := combine (fun u z => u - sup j * z) g[j]! w
        D := D.set! (b + 2 * j) x
  let solved := D
  return tabulate (N + 1) fun n =>
    let (RZ, _, RT, Rq) := rhs n
    let d := solved[n]!
    let change := onParts I.temperature d
    let h := Fix.ofRat I.h
    -- `postVorticity`, and the equations for temperature and surface pressure.
    (if n < a then RZ else combine (· - ·) first[n]! (overRot n (coupled solved n)), d,
      combine (fun u z => u - z.scale h) RT change,
      Rq - ⟨.ofRat (I.h * I.pressure d.re), .ofRat (I.h * I.pressure d.im)⟩)

/-! ### Diffusion and filter

The definitions in `Diffusion.lean` are about real numbers, so this part repeats their formulas.
-/

/-- `coefficient` for 19 levels, for a grid that is not linear and a top that is not high, without additional damping.
The level `k` counts from 0 and the time step is `dt`. -/
def diffusion (dt : ℚ) (k n : Nat) : ℚ :=
  let N := truncation
  let M := rows - 1
  let ratio (M : Nat) : ℚ := (n * (n + 1) : Nat) / (M * (M + 1) : Nat)
  let s : ℚ := min 16 (2 ^ (6 - (k + 1))) - 1
  let g := N / 2
  (if 0 < s then (ratio M ^ 2 * s + ratio M ^ 2) / 108000 else 0) +
    if g < n then
      1 / (2 * N) / dt * ratio N ^ 2 * (Fix.exp (.ofRat (-1 / 2 * ((n : ℚ) - N) ^ 2 / ((n : ℚ) - g) ^ 2))).toRat ^ 2
    else 0

/-- `filter`. For truncation 21, `filterStart` is 13 and `filterShift` is 4. -/
def filterFactor (n : Nat) : ℚ :=
  let i : ℚ := n + 4
  let s : ℚ := if 13 < i then 32 * (Fix.exp (.ofRat (-1 / 2 * ((i - truncation) ^ 2 / (i - 13) ^ 2)))).toRat else 0
  1 / (1 + s * s)

/-! ### The comparison -/

/-- The values of a function on the levels, computed once. -/
structure Column where
  values : Array ℚ

instance : CoeFun Column (fun _ => Nat → ℚ) := ⟨fun c i => c.values[i]!⟩
instance : Coe Column (Nat → ℚ) := ⟨fun c i => c.values[i]!⟩

/-- Compute a step from the state `before` it, and compare the results with those in `after`. -/
def compareStep (table : IO.Ref (Array Row)) (vertical before after : System.FilePath) : IO Unit := do
  let d ← readData vertical
  let old ← IO.FS.readBinFile before
  let new ← IO.FS.readBinFile after
  let L := levels
  let fn (a : Array ℚ) (i : Nat) : ℚ := a[i]!
  let tab (f : Nat → ℚ) : Column := ⟨tabulate L fun i => shorten (f i)⟩
  let values := d.values vertical
  let columns ← (Array.range L).mapM fun j => values "matrix" (j + 1) 1 (L + 1)
  let M (k j : Nat) : ℚ := (columns[j]!)[k]!
  let r := fn (← values "rdetah" 0 1 L)
  let dA := fn (← values "dela" 0 1 L)
  let dB := fn (← values "delb" 0 1 L)
  let A := fn (← values "a_full" 0 1 L)
  let B := fn (← values "b_full" 0 1 L)
  let Ah := fn (← values "a_half" 0 0 (L + 1))
  let Bh := fn (← values "b_half" 0 0 (L + 1))
  let const ← values "si_const" 0 1 4
  let (Rd, κ, Tr, pr) := (const[0]!, const[1]!, const[2]!, const[3]!)
  let sdp := fn (← values "si_delp" 0 1 L)
  let sδ := fn (← values "si_lnpr" 0 1 L)
  let sp := fn (← values "si_laf" 0 1 L)
  -- Half the time step, and the constants of the model (`SUCST`, `SUSTA`).
  let h : ℚ := 1800
  let day : ℚ := 86400
  let pi := Fix.pi.toRat
  let year := shorten (36525 / 100 * day * 2 * pi / (6283076 / 1000000))
  let omega := shorten (2 * pi / (day / (1 + day / year)))
  let Ts : ℚ := 28815 / 100
  let p₀ : ℚ := 101325
  let eta (i : Nat) : ℚ := Ah i / p₀ + Bh i
  let α : ℚ := 65 / 10000 * Rd / (980665 / 100000)
  let reference (k : Nat) : ℚ := Ts * (Fix.exp (Fix.ofRat α * Fix.log (Fix.ofRat
    (((Ah k + Ah (k + 1)) / 2 + (Bh k + Bh (k + 1)) / 2 * p₀) / p₀)))).toRat
  -- `levelCorrection`
  let correction (a b : ℚ) : ℚ :=
    let p := a + b * p₀
    if b = 0 then 0 else
      b * α * (Ts * (Fix.exp (Fix.ofRat α * Fix.log (Fix.ofRat (p / p₀)))).toRat) * p₀ / p
  let cFull := tab fun i => correction ((Ah i + Ah (i + 1)) / 2) ((Bh i + Bh (i + 1)) / 2)
  let cHalf := fn (tabulate (L + 1) fun i => shorten (correction (Ah i) (Bh i)))

  -- Part 1: the terms at the grid points, from the transform to the grid.
  let t := Transform.make truncation rows
  let lap := tabulate (truncation + 4) inverseLaplacian
  let windOf (ζ δ : Array (Array Cplx)) : Array ℚ × Array ℚ :=
    let at' (f : Array (Array Cplx)) (m n : Nat) : Cplx := (f[m]!)[n]!
    let ψ (m n : Nat) : Cplx := (at' ζ m n).scale lap[n]!
    let χ (m n : Nat) : Cplx := (at' δ m n).scale lap[n]!
    ((t.toGrid (t.once (t.wind ψ χ)) true).map Fix.toRat,
      (t.toGrid (t.once (t.wind (fun m n => 0 - χ m n) ψ)) true).map Fix.toRat)
  let gradOf (f : Array (Array Cplx)) : Array ℚ × Array ℚ :=
    ((t.toGrid f true true).map Fix.toRat,
      (t.toGrid (t.once (t.wind (fun m n => 0 - (f[m]!)[n]!) fun _ _ => 0)) true).map Fix.toRat)
  let value (f : Array (Array Cplx)) : Array ℚ := (t.toGrid f false).map Fix.toRat
  let level (f k : Nat) := spectralField old (f * L * spectralSize) k L
  let single (f : Nat) := spectralField old ((3 * L + f) * spectralSize) 0 1
  let filtered (f k : Nat) := spectralField old (((3 + f) * L + 2) * spectralSize) k L
  let q ← single 0
  let φ ← single 1
  let qv := t.toGrid q false
  let (qx, qy) := gradOf q
  let φv := value φ
  let (φx, φy) := gradOf φ
  let all ← (Array.range L).mapM fun k => do
    let ζ ← level 0 k
    let δ ← level 1 k
    let T ← level 2 k
    let (U, V) := windOf ζ δ
    let (Tx, Ty) := gradOf T
    let (gx, gy) := windOf (← filtered 0 k) (← filtered 1 k)
    return #[U, V, value δ, value T, Tx, Ty, gx, gy, ← gridField old 7 k, ← gridField old 8 k]
  let column (p : Nat) : Array (Array ℚ) := Id.run do
    let get (f k : Nat) : ℚ := ((all[k]!)[f]!)[p]!
    let (u, v, D, T, Tx, Ty) := (get 0, get 1, get 2, get 3, get 4, get 5)
    let f := shorten (2 * omega * t.μ[p / (2 * rows)]!.toRat)
    let ps := (Fix.exp qv[p]!).toRat
    let (qx, qy, φ, φx, φy) := (qx[p]!, qy[p]!, φv[p]!, φx[p]!, φy[p]!)
    let (px, py) := (shorten (ps * qx), shorten (ps * qy))
    let dp := tab (thickness dA dB ps)
    let P := tab (thickness A B ps)
    let δ := tab (levelDelta dp P)
    let vp := tab fun k => u k * px + v k * py
    let F := tab (fluxDivergence D dp dB vp)
    let S := shorten (surfacePressureTendency L M r F)
    let flux := tab (verticalFlux L M r B F)
    let ω := tab (pressureVelocity L M r B P vp F)
    let coef := tab (deltaCoefficient dB B dp P)
    let gradient (Tx : Nat → ℚ) (px φx : ℚ) : Column :=
      let δx := tab fun k => coef k * px
      let G := tab (geopotentialGradient L M Rd φx r T Tx δ δx)
      tab (pressureGradient Rd T B P G px)
    let Gx := gradient Tx px φx
    let Gy := gradient Ty py φy
    let g := groundTerm Rd Ts φ
    let (gx, gy) := (groundTerm Rd Ts φx, groundTerm Rd Ts φy)
    return tabulate L fun k =>
      let su := siGeopotential L M Rd Tr r sδ Tx qx k
      let sv := siGeopotential L M Rd Tr r sδ Ty qy k
      let st := siTemperature L M κ Tr r sdp sp D k
      let ss := siPressure L M pr r sdp D
      -- The gradient of the step before, filtered minus unfiltered.
      let ax := Gx k - (get 8 k - get 6 k)
      let ay := Gy k - (get 9 k - get 7 k)
      let vg := u k * gx + v k * gy
      let w := flux k / dp k
      #[u k, v k, etaVelocity (flux k) (eta (k + 1) - eta k) (dp k),
        residual 0 (rateU h (-ax) f (v k)) (linearU h su f (v k)),
        residual 0 (rateV h (-ay) f (u k)) (linearV h sv f (u k)),
        residual 0 (temperatureRate h (κ * T k * ω k) (cFull k) (cHalf k) (cHalf (k + 1)) vg w g)
          (linearTemperature h Rd Rd st),
        residual 0 (pressureRate h (u k * qx + v k * qy) vg (-S) ps) (h * ss),
        Gx k, Gy k, linearU h su f (v k), linearV h sv f (u k), linearTemperature h Rd Rd st, h * ss]
  let terms := parallel points column
  let compare (routine quantity : String) (field : Nat) (want : Nat → Nat → ℚ) : IO Unit := do
    let got ← (Array.range L).mapM (gridField new field)
    let w := tabulate (L * points) fun j => want (j / points) (j % points)
    let size := w.foldl (fun s x => max s (toFloat x).abs) 0
    check table after routine quantity got.flatten w (fun _ => tolerance * size) (2 * tolerance)
  let names := #[("INV_TRANS", "`u`"), ("INV_TRANS", "`v`"), ("LAVENT", "vertical wind"),
    ("LATTEX", "residual for `u`"), ("LATTEX", "residual for `v`"),
    ("LATTEX", "residual for temperature"), ("LATTES", "residual for pressure"),
    ("GPGRP", "pressure gradient, east"), ("GPGRP", "pressure gradient, north")]
  for ((routine, quantity), i) in names.zipIdx do
    compare routine quantity i fun k p => ((terms[p]!)[k]!)[i]!

  -- Part 2: the departure points. The fields of the step before, and its departure points, are in the file `before`.
  let previous ← (Array.range L).mapM fun k => #[0, 1, 2, 9, 10, 11, 3, 4, 5, 6].mapM fun f => gridField old f k
  let wind (i k p : Nat) : ℚ := ((terms[p]!)[k]!)[i]!
  let last (i k p : Nat) : ℚ := ((previous[k]!)[i]!)[p]!
  let g := Grid.make t Ah Bh fun k => A k + B k * p₀
  let extrapolated := tabulate L fun k => parallel points fun p =>
    let now := tabulate 3 fun i => wind i k p
    let past := tabulate 3 fun i => last i k p
    (g.vector p (2 * now[0]! - past[0]!) (2 * now[1]! - past[1]!)).map Fix.toRat
      |>.push (shorten (if k < mixedLevels then now[2]! + share now[2]! past[2]! * (now[2]! - past[2]!)
        else 2 * now[2]! - past[2]!))
  let departure := parallel (L * points) fun q =>
    let (k, p) := (q / points, q % points)
    g.departure extrapolated h k p (g.vector p (wind 0 k p) (wind 1 k p)) (wind 2 k p) (last 2 k p)
      (last 3 k p, last 4 k p, last 5 k p)
  compare "LARMES_XYZ" "longitude" 9 fun k p => departure[k * points + p]!.1
  compare "LARMES_XYZ" "latitude" 10 fun k p => departure[k * points + p]!.2.1
  compare "LARMES_XYZ" "vertical coordinate" 11 fun k p => departure[k * points + p]!.2.2

  -- Part 3: the new state. First the interpolation to the departure points, `LAPINEB` and `PFIXER`.
  -- Of each residual, `implicit` is the part that is treated implicitly, and `explicit` the rest.
  let implicit (i k p : Nat) : ℚ := wind (9 + i) k p
  let explicit (i k p : Nat) : ℚ := wind (3 + i) k p - implicit i k p
  let ground := φv.map fun φ => shorten (groundTerm Rd Ts φ)
  let logs := qv.map fun q => shorten q.toRat
  let fields := tabulate L fun k => parallel points fun p =>
    let slow (i : Nat) := shorten (atDeparture 0 (explicit i k p) (implicit i k p) (last (6 + i) k p) 0)
    #[wind 0 k p, wind 1 k p, ((all[k]!)[3]!)[p]!, slow 0, slow 1, slow 2, slow 3]
  let advected := parallel points fun p =>
    let places := tabulate L fun k =>
      let (l, θ, η) := departure[k * points + p]!
      (g.around (if k < specialLevels then 2 else 0) l θ η).store
    let field (i k p : Nat) : ℚ := ((fields[k]!)[p]!)[i]!
    let values := tabulate L fun k =>
      let a := places[k]!
      let s := a.stencil
      let (l, θ, _) := departure[k * points + p]!
      let (c, e) := g.turn p l θ
      let (u, v) := newWind s c e (a.values (field 0) (-1)) (a.values (field 1) (-1)) (a.values (field 3) (-1))
        (a.values (field 4) (-1)) (wind 3 k p) (wind 4 k p)
      let T := newTemperature s (100 / 2 ^ 52) (fun k => cFull.values.getD (k - 1) 0) (a.values (field 2))
        (a.values (field 5)) (a.values (fun _ p => ground[p]!) 1 1) (k + 1) ground[p]! (wind 5 k p)
      #[shorten u, shorten v, shorten T]
    let flat (x : Array ℚ) (k : Nat) := (places[k]!).values (fun _ p => x[p]!) 1 1
    let q := newPressure L M r dB (fun k => (places[k]!).stencil) (flat logs) (flat ground)
      (fun k => (places[k]!).values (field 6)) (fun k => explicit 3 k p) ground[p]!
    (values, shorten q)
  let area (p : Nat) : ℚ := (t.weight[p / (2 * rows)]!).toRat / (2 * rows)
  let pressureOf (q : Array ℚ) := tabulate points fun p => shorten (Fix.exp (.ofRat q[p]!)).toRat
  let mean (q : Array ℚ) : ℚ := let P := pressureOf q; total (fun p : Fin points => area p) (fun p => P[p.val]!)
  let factor := (Fix.log (.ofRat (mean logs / mean (advected.map (·.2))))).toRat
  let newLogs := tabulate points fun p => .ofRat (advected[p]!.2 + factor + implicit 3 0 p)

  -- The transform to spectral space, the implicit equations, and diffusion.
  let windSpectral (u v : Nat → Nat → ℚ) (k : Nat) : Array (Array Cplx) × Array (Array Cplx) :=
    let U := t.toSpectral (tabulate points fun p => .ofRat (u k p)) true
    let V := t.toSpectral (tabulate points fun p => .ofRat (v k p)) true
    (t.curl U V, t.curl (V.map fun v => v.map fun x => 0 - x) U)
  let spectral := (tabulate L fun k => Task.spawn fun _ =>
    let value (i k p : Nat) : ℚ := ((advected[p]!.1)[k]!)[i]!
    let (ζ, δ) := windSpectral (value 0) (value 1) k
    (ζ, δ, t.toSpectral (tabulate points fun p => .ofRat (value 2 k p)) false)).map Task.get
  let spectralLogs := t.toSpectral newLogs false
  let I : Implicit :=
    { h, rotation := 2 * omega
      geopotential := fun T q => siGeopotential L M Rd Tr r sδ T q
      temperature := fun D => siTemperature L M κ Tr r sdp sp D
      pressure := fun D => siPressure L M pr r sdp D
      matrix := Id.run do
        -- Column `j` of `siMatrix` is the operator for a divergence of one at level `j`.
        let columns := tabulate L fun j =>
          let c := tab (siOperator L M Rd κ Tr pr r sdp sp fun i => if i = j then 1 else 0)
          c.values
        return tabulate L fun k => tabulate L fun j => .ofRat (columns[j]!)[k]! }
  let solved := (tabulate (truncation + 1) fun m => Task.spawn fun _ =>
    let ε := tabulate (truncation + 4) fun n => ((t.ε[m]!)[n]!).toRat
    I.solve (ε[·]!) m fun n =>
      (tabulate L fun k => (spectral[k]!.1[m]!)[n]!, tabulate L fun k => (spectral[k]!.2.1[m]!)[n]!,
        tabulate L fun k => (spectral[k]!.2.2[m]!)[n]!, (spectralLogs[m]!)[n]!)).map Task.get
  let correctionT := tab fun k => if 21665 / 100 < reference k then cFull k else 0
  let damping := tabulate L fun k => tabulate (truncation + 1) fun n => 2 * h * diffusion (2 * h) k n
  let diffused (i k m n : Nat) : Cplx :=
    let (ζ, δ, T, q) := (solved[m]!)[n]!
    let K := (damping[k]!)[n]!
    let c := Fix.ofRat (if m = 0 then 1 else 1 / (1 + K))
    match i with
    | 0 => (ζ[k]!).scale c
    | 1 => (δ[k]!).scale c
    | 2 => if m = 0 then T[k]! else (T[k]! + q.scale (.ofRat (correctionT k * K))).scale c
    | _ => q
  let gradients := (tabulate L fun k => Task.spawn fun _ => windSpectral (wind 7) (wind 8) k).map Task.get
  let waves := (Array.range (truncation + 1)).flatMap fun m => tabulate (truncation + 1 - m) fun i => (m, m + i)
  -- The errors of two fields that come from the same vector field are divided by the largest value of both.
  let compareSpectral (routine : String) (tolerance : Float)
      (group : List (String × Nat × Nat × (Nat → Nat → Nat → Cplx))) : IO Unit := do
    let all := group.map fun (quantity, start, count, want) =>
      let parts (f : Nat → Nat → Nat → Cplx) : Array ℚ := (Array.range count).flatMap fun k =>
        waves.flatMap fun (m, n) => let x := f k m n; #[x.re.toRat, x.im.toRat]
      (quantity, start, count, parts, parts want)
    let size := all.foldl (fun s (_, _, _, _, w) => w.foldl (fun s x => max s (toFloat x).abs) s) (0 : Float)
    for (quantity, start, count, parts, want) in all do
      let got ← (Array.range count).mapM fun k => spectralField new (start * spectralSize) k count
      check table after routine quantity (parts fun k m n => ((got[k]!)[m]!)[n]!) want (fun _ => tolerance * size)
        1e-6
  compareSpectral "the whole step" 3e-12 [("vorticity", 0, L, diffused 0), ("divergence", L, L, diffused 1)]
  compareSpectral "the whole step" tolerance [("temperature", 2 * L, L, diffused 2)]
  compareSpectral "the whole step" tolerance [("logarithm of surface pressure", 3 * L, 1, diffused 3)]
  compareSpectral "SPFILT" tolerance
    [("pressure gradient, vorticity", 3 * L + 2, L, fun k m n =>
        (((gradients[k]!).1[m]!)[n]!).scale (.ofRat (filterFactor n))),
      ("pressure gradient, divergence", 4 * L + 2, L, fun k m n => ((gradients[k]!).2[m]!)[n]!)]

def main : List String → IO UInt32
  | vertical :: first :: rest => do
    let table ← IO.mkRef #[]
    let mut before := first
    for after in rest do
      compareStep table vertical before after
      before := after
    IO.println s!"{rest.length} steps, all errors within the tolerance.\n"
    printTable (← table.get)
    return 0
  | _ => throw (.userError "usage: DryStep.lean VERTICAL STATE STATE...")

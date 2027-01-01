import Bjerknes.Advection.Interpolation
import Bjerknes.Advection.Search
import Bjerknes.Advection.TimeScheme
import Bjerknes.Advection.DeparturePoint
import Bjerknes.Column.Continuity
import Bjerknes.Column.PressureGradient
import Bjerknes.Dynamics.SemiImplicitMatrix
import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.FixedPoint

/-!
# Compare dry steps of OpenIFS with the definitions

Usage: `lake env lean --run step/DryStep.lean VERTICAL STATE STATE...`, where `VERTICAL` is the output of the driver in
`vertical/` for 19 levels, and the states are the restart files after consecutive steps.

A restart file holds the state as spectral coefficients, and grid-point fields that the last step computed from the
state before it, for use in the next step. We compute these fields from one file and compare them with the next file:
first the terms of the equations at the grid points, then the departure points.

Where the definitions of the library can be evaluated on fractions, we evaluate them. The transform to the grid,
`levelCorrection`, and all formulas with a square root, an exponential or a trigonometric function are repeated here or
in `Bjerknes/Numeric/FixedPoint.lean`, with 200 binary digits after the point. Intermediate results are rounded to 160
binary digits after the point. The tolerance is not a proved bound for the rounding errors of the Fortran.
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

/-- Round to 160 binary digits after the point, so that fractions stay short. -/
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

namespace Grid

/-- `Ah` and `Bh` are the coefficients of the half levels. -/
def make (t : Transform) (Ah Bh : Nat → ℚ) : Grid :=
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
  { wave := t.wave, sinLat := t.μ, cosLat, eta, step, table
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

/-- Interpolate fields linearly to longitude `l`, latitude `θ` and vertical coordinate `η`. The fields are given level
by level and point by point, as arrays of `count` numbers. -/
def linearAt (count : Nat) (fields : Array (Array (Array ℚ))) (l θ η : ℚ) : Array ℚ :=
  let lat (j : Int) : ℚ := g.latitude[(j + 1).toNat]!
  let row := rowBefore g.scale g.halfPi lat θ
  let above := levelBefore g.step (g.eta[·]!) levels (g.table[·]!) η
  let first := column g.density l
  let w := pointWeights (fun j : Fin 4 => lat (row - 1 + j.val)) (fun _ => (first : ℚ) / g.density)
    (fun _ => 1 / g.density) θ l
  let dver := (η - g.eta[above]!) / (g.eta[above + 1]! - g.eta[above]!)
  -- Point `i` of the four in row `j` of the four.
  let point (j i : Nat) : Nat :=
    let r : Int := row - 1 + j
    let m := mirrorRow rows r
    let i : Int := first - 1 + i
    let i := if m = r then i else oppositePoint (2 * rows) i
    ((m - 1) * (2 * rows) + i % (2 * rows)).toNat
  tabulate count fun f => shorten <| trilinear w dver fun k j i =>
    -- Only the inner points are used. Level `above` is number `above - 1` in the array.
    if k = 0 ∨ k = 3 then 0 else ((fields[above + k.val - 2]!)[point j i]!)[f]!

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
    let f := g.linearAt 4 fields l θ η
    let y := tabulate 3 fun i => (radius : Fix) * R[i]! - Fix.ofRat h * (Fix.ofRat f[i]! + V[i]!)
    let a := Fix.angle y[1]! y[0]!
    l := shorten (if a.raw < 0 then a + 2 * Fix.pi else a).toRat
    θ := shorten (Fix.angle y[2]! (Fix.sqrt (y[0]! * y[0]! + y[1]! * y[1]!))).toRat
    η := clip (shorten (arrival - h * (f[3]! + w)))
  return (l, θ, η)

end Grid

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
        Gx k, Gy k]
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
  let previous ← (Array.range L).mapM fun k => #[0, 1, 2, 9, 10, 11].mapM fun f => gridField old f k
  let wind (i k p : Nat) : ℚ := ((terms[p]!)[k]!)[i]!
  let last (i k p : Nat) : ℚ := ((previous[k]!)[i]!)[p]!
  let g := Grid.make t Ah Bh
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

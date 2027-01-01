import Bjerknes.Advection.TimeScheme
import Bjerknes.Advection.DeparturePoint
import Bjerknes.Column.Continuity
import Bjerknes.Column.PressureGradient
import Bjerknes.Dynamics.SemiImplicitMatrix
import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.FixedPoint

/-!
# Compare the grid-point terms of a step of OpenIFS with the definitions

Usage: `lake env lean --run step/GridTerms.lean VERTICAL STATE STATE...`, where `VERTICAL` is the output of the driver
in `vertical/` for 19 levels, and the states are the restart files after consecutive steps.

A restart file holds the state as spectral coefficients, and grid-point fields that the last step computed from the
state before it, for use in the next step. We compute these fields from the coefficients in one file and compare them
with the next file.

Column by column we evaluate the definitions of the library themselves, on fractions. Before that, the transform to the
grid, the exponential function and `levelCorrection` are computed with 200 binary digits after the point
(`Bjerknes/Numeric/FixedPoint.lean`). Intermediate results are rounded to 160 binary digits after the point. The
tolerance is not a proved bound for the rounding errors of the Fortran.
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

/-- The values of a function on the levels, computed once. -/
structure Column where
  values : Array ℚ

instance : CoeFun Column (fun _ => Nat → ℚ) := ⟨fun c i => c.values[i]!⟩
instance : Coe Column (Nat → ℚ) := ⟨fun c i => c.values[i]!⟩

/-- Compute the grid-point terms of a step from the state `before` it, and compare them with those in `after`. -/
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

  -- The transform to the grid.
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
  let tasks := (Array.range points).map fun p => Task.spawn fun _ => column p
  let want := tasks.map Task.get
  let names := #[("INV_TRANS", "`u`"), ("INV_TRANS", "`v`"), ("LAVENT", "vertical wind"),
    ("LATTEX", "residual for `u`"), ("LATTEX", "residual for `v`"),
    ("LATTEX", "residual for temperature"), ("LATTES", "residual for pressure"),
    ("GPGRP", "pressure gradient, east"), ("GPGRP", "pressure gradient, north")]
  for ((routine, quantity), i) in names.zipIdx do
    let got ← (Array.range L).mapM (gridField new i)
    let w := tabulate (L * points) fun j => ((want[j % points]!)[j / points]!)[i]!
    let size := w.foldl (fun s x => max s (toFloat x).abs) 0
    check table after routine quantity got.flatten w (fun _ => tolerance * size) (2 * tolerance)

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
  | _ => throw (.userError "usage: GridTerms.lean VERTICAL STATE STATE...")

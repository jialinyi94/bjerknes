import Bjerknes.Column.LayerCoefficients
import Bjerknes.Dynamics.SemiImplicitMatrix
import Bjerknes.Numeric.Binary64
import Bjerknes.Numeric.Bounds

/-!
# Compare the vertical operators of OpenIFS with their definitions

Usage: `lake env lean --run vertical/Operators.lean FILE.out...`, for files written by `driver.F90`.

The definitions in `Bjerknes` hold for any field. Here they are evaluated with rational numbers, so
without rounding, on exactly the numbers that the Fortran routine read. Each routine is compared on its
own: what an earlier routine computed is an input. Only `PRESF` is compared with the integral of the
thicknesses, which combines `SUVFE_ADJUST_AB` and `GPHPRE`. The integral matrix is an input too. So this checks
the definitions of the routines that use the matrix, not the matrix.

The program fails if an error exceeds the rounding estimate, if an estimate is not small, or if a
number is missing. The estimate adds the largest possible rounding error of every operation to first
order, in any order of summation. It is not proved. It is computed in floating point and only decides
pass or fail.
-/

open Bjerknes.Column Bjerknes.Dynamics Bjerknes.Numeric

/-- Half the distance from 1 to the next binary64 number: the largest relative rounding error. -/
def u : Float := 1.1102230246251565e-16

/-- Estimates above this share of the largest value would let a wrong definition pass. -/
def estimateLimit : Float := 1e-11

structure Row where
  routine : String
  quantity : String
  count : Nat := 0
  /-- Largest error and largest estimate, relative to the largest value in the column. -/
  error : Float := 0
  estimate : Float := 0
  /-- Largest ratio of an error to its estimate. -/
  ratio : Float := 0

abbrev Data := Std.HashMap (String × Nat × Nat) ℚ

def read (path : System.FilePath) : IO Data := do
  let mut out : Data := {}
  for line in ← IO.FS.lines path do
    let fail {β : Type} : IO β := throw (.userError s!"{path}: unexpected line: {line}")
    match (line.split ' ').toStringList with
    | [name, k, c, h] =>
      let some k := k.toNat? | fail
      let some c := c.toNat? | fail
      let some v := parseHex h | fail
      if out.contains (name, k, c) then fail
      out := out.insert (name, k, c) v
    | _ => fail
  return out

/-- Column of `SIB` for the divergence `D`, with the temperature change computed once. -/
def siColumn (n : ℕ) (M : ℕ → ℕ → ℚ) (R κ Tr pr : ℚ) (r dp p D : ℕ → ℚ) : Array ℚ :=
  let T := table n (siTemperature n M κ Tr r dp p D)
  let q := siPressure n M pr r dp D
  table n (siGeopotential n M R Tr r (fun j => dp j / p j)
    (lookup T (siTemperature n M κ Tr r dp p D)) q)

/-- The shortcut gives the values of the definition. -/
theorem siColumn_eq (n : ℕ) (M : ℕ → ℕ → ℚ) (R κ Tr pr : ℚ) (r dp p D : ℕ → ℚ) :
    siColumn n M R κ Tr pr r dp p D = table n (siOperator n M R κ Tr pr r dp p D) := by
  simp only [siColumn, lookup_table]
  rfl

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← read path
  let fail {β : Type} (m : String) : IO β := throw (.userError s!"{path}: {m}")
  let mut n := 0
  while d.contains ("rdetah", n + 1, 0) do n := n + 1
  if n == 0 then fail "no layers"
  -- `count` values of a quantity, from Fortran index `first` on.
  let values (name : String) (c first count : ℕ) : IO (Array ℚ) :=
    (Array.range count).mapM fun i => match d[(name, first + i, c)]? with
      | some v => pure v
      | none => fail s!"missing: {name} {first + i} {c}"
  let one (name : String) (c : ℕ) : IO ℚ := return (← values name c 1 1)[0]!
  let fn (a : Array ℚ) (i : ℕ) : ℚ := a[i]!
  let abs (x : ℚ) : Float := (toFloat x).abs
  let check (routine quantity : String) (got want : Array ℚ) (estimate : ℕ → Float) : IO Unit := do
    unless got.size == want.size do fail s!"{quantity}: wrong number of values"
    let size := (want.map abs).foldl max 0
    let mut w : Row := { routine, quantity }
    for i in [0:want.size] do
      let error := abs (got[i]! - want[i]!)
      let e := estimate i
      unless error ≤ e do
        fail s!"{routine}, {quantity} {i}: error {short error}, estimate {short e}"
      unless e ≤ estimateLimit * size do
        fail s!"{routine}, {quantity} {i}: estimate {short e} is too large to test {short size}"
      -- Where the estimate is zero, so is the error.
      let ratio := if e == 0 then 0 else error / e
      w := { w with
        count := w.count + 1, error := max w.error (error / size)
        estimate := max w.estimate (e / size), ratio := max w.ratio ratio }
    rows.modify fun a => match a.findIdx? fun v => v.routine == routine && v.quantity == quantity with
      | none => a.push w
      | some j => a.modify j fun v => { v with
          count := v.count + w.count, error := max v.error w.error
          estimate := max v.estimate w.estimate, ratio := max v.ratio w.ratio }

  -- Columns 1 and `n + 2` of the Fortran matrix belong to the two ends.
  let columns ← (Array.range n).mapM fun j => values "matrix" (j + 1) 1 (n + 1)
  let M (k j : ℕ) : ℚ := (columns[j]!)[k]!
  let r := fn (← values "rdetah" 0 1 n)
  let absM := columns.map (·.map abs)
  let N := n.toFloat
  /- Sum over the layers of `|M k j| x j`. -/
  let weigh (x : Array Float) (k : ℕ) : Float :=
    (List.range n).foldl (fun s j => s + (absM[j]!)[k]! * x[j]!) 0
  let ar := table n fun i => abs (r i)

  -- VERDISINT and VERINT
  for c in [1, 2] do
    let x := fn (← values "int_x" c 1 n)
    let s := weigh (table n (abs <| x ·))
    let above := table (n + 1) (integralAbove n M x)
    check "VERDISINT" "integral from the top" (← values "itop" c 1 (n + 1)) above (N * u * s ·)
    let below := table (n + 1) fun k => -integralBelow n M x k
    check "VERDISINT" "minus the integral to the surface" (← values "ibot" c 1 (n + 1)) below
      fun k => if k == n then 0 else N * u * (s k + s n) + u * abs below[k]!

  -- SUVFE_ADJUST_AB
  let A := fn (← values "a_half" 0 0 (n + 1))
  let B := fn (← values "b_half" 0 0 (n + 1))
  let p₀ ← one "p00" 0
  let dela ← values "dela" 0 1 n
  let delb ← values "delb" 0 1 n
  let afull ← values "a_full" 0 1 n
  let bfull ← values "b_full" 0 1 n
  do
    let P := abs p₀
    let dB := table n (adjustedB n M r (diff B))
    let b := table n fun i => abs dB[i]!
    let rounding := weigh (table n fun i => b[i]! * ar[i]!) n
    let eB := table n fun i => u * b[i]! * (2 + (N + 2) * rounding)
    check "SUVFE_ADJUST_AB" "`VDELB`" delb dB (eB[·]!)
    check "SUVFE_ADJUST_AB" "`VBF`" bfull (table n (integralOfDiff n M r (fn dB)))
      (weigh (table n fun i => (eB[i]! + (N + 1) * u * b[i]!) * ar[i]!))
    let dA := table n (adjustedA n M r p₀ (diff A) (fn dB))
    let a := table n fun i => abs dA[i]!
    let factor := abs (adjustmentFactor n M r p₀ (diff A) (fn dB))
    let eOne := weigh (table n fun i => (eB[i]! + (N + 1) * u * b[i]!) * ar[i]!) n
    let eZ := table n fun i => (eB[i]! + b[i]! * (eOne + 2 * u)) * ar[i]!
    let w := table n fun i => abs (diff A i * r i / p₀ + dB[i]! * r i)
    let eW := table n fun i => 3 * u * abs (diff A i) * ar[i]! / P + eZ[i]! + u * w[i]!
    let eS := weigh (table n fun i => eW[i]! + N * u * w[i]!) n
    let eA := table n fun i =>
      (eW[i]! / factor + w[i]! * eS / (factor * factor) + u * w[i]! / factor + eZ[i]!) * P / ar[i]! + 3 * u * a[i]!
    check "SUVFE_ADJUST_AB" "`VDELA`" dela dA (eA[·]!)
    check "SUVFE_ADJUST_AB" "`VAF`" afull (table n (integralOfDiff n M r (fn dA)))
      (weigh (table n fun i => (eA[i]! + (N + 1) * u * a[i]!) * ar[i]!))

  -- GPHPRE and GPGEO
  let gas ← one "gas" 0
  for c in [1, 2] do
    let ps ← one "col_ps" c
    let presh ← values "presh" c 0 (n + 1)
    let delp ← values "delp" c 1 n
    let presf ← values "presf" c 1 n
    let lnpr ← values "lnpr" c 1 n
    let half := table (n + 1) (halfPressure A B ps)
    check "GPHPRE" "`PRESH`" presh half fun k => u * (abs (B k * ps) + abs half[k]!)
    let thick := table n (thickness (fn dela) (fn delb) ps)
    check "GPHPRE" "`DELP`" delp thick fun i => u * (abs (delb[i]! * ps) + abs thick[i]!)
    let full := table n (integralOfDiff n M r (fn thick))
    let s := weigh (table n fun i => (abs dela[i]! + abs (delb[i]! * ps)) * ar[i]!)
    check "GPHPRE" "`PRESF`" presf full
      fun k => (N + 1) * u * s k + u * (abs (bfull[k]! * ps) + abs full[k]!)
    let relative (m : Float) (want : Array ℚ) (i : ℕ) : Float := m * u * abs want[i]!
    let δ := table n (levelDelta (fn delp) (fn presf))
    check "GPHPRE" "`LNPR`" lnpr δ (relative 2 δ)
    let ρ := table n (levelRtgr (fn bfull) (fn presf))
    check "GPHPRE" "`RTGR`" (← values "rtgr" c 1 n) ρ (relative 2 ρ)
    let α := table n (levelAlpha (fn presh) (fn presf))
    check "GPHPRE" "`ALPH`" (← values "alph" c 1 n) α (relative 3 α)
    let phis ← one "col_phis" c
    let T := fn (← values "col_t" c 1 n)
    let x := table n fun i => abs (gas * T i * lnpr[i]!)
    check "GPGEO" "`PHI`" (← values "phi" c 0 (n + 1))
      (table (n + 1) (halfGeopotential n gas phis T (fn lnpr))) fun k =>
        let sum := (List.range n).foldl (fun s j => if k ≤ j then s + x[j]! else s) 0
        2 * u * sum + (n - k).toFloat * u * (abs phis + sum)
    let phif := table n (operatorGeopotential n M gas phis r T (fn lnpr))
    let s := weigh (table n fun i => x[i]! * ar[i]!)
    check "GPGEO" "`PHIF`" (← values "phif" c 1 n) phif
      fun k => (N + 4) * u * (s k + s n) + u * abs phif[k]!

  -- SITNU, SIGAM and SUBMAT
  let const ← values "si_const" 0 1 4
  let (R, κ, Tr, pr) := (const[0]!, const[1]!, const[2]!, const[3]!)
  let dp := fn (← values "si_delp" 0 1 n)
  let δ := fn (← values "si_lnpr" 0 1 n)
  let p := fn (← values "si_laf" 0 1 n)
  for c in [1, 2] do
    let D := fn (← values "si_div" c 1 n)
    let s := weigh (table n fun i => abs (D i * dp i) * ar[i]!)
    check "SITNU" "`PT`" (← values "si_dt" c 1 n) (table n (siTemperature n M κ Tr r dp p D))
      fun k => (N + 6) * u * abs (κ * Tr / p k) * s k
    check "SITNU" "`PSP`" (← values "si_dq" c 1 1) #[siPressure n M pr r dp D]
      fun _ => (N + 4) * u * s n / abs pr
    let T := fn (← values "si_t" c 1 n)
    let q ← one "si_q" c
    let s := weigh (table n fun i => abs (R * T i * δ i) * ar[i]!)
    check "SIGAM" "`PD`" (← values "si_gam" c 1 n) (table n (siGeopotential n M R Tr r δ T q))
      fun k => (N + 5) * u * (s k + s n) + 3 * u * abs (q * R * Tr)
  for j in [0:n] do
    let D (i : ℕ) : ℚ := if i = j then 1 else 0
    let t := table n fun i => abs (κ * Tr * dp j / p i) * ar[j]! * (absM[j]!)[i]!
    let s := weigh (table n fun i => abs (R * dp i / p i) * t[i]! * ar[i]!)
    let q := (absM[j]!)[n]! * abs (dp j / pr * R * Tr) * ar[j]!
    check "SUBMAT" "`SIB`" (← values "si_b" (j + 1) 1 n) (siColumn n M R κ Tr pr r dp p D)
      fun k => (2 * N + 12) * u * (s k + s n + q)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "no files given"
    return 1
  let rows ← IO.mkRef #[]
  for a in args do compareFile rows a
  IO.println s!"{args.length} files, all errors within the rounding estimate.\n"
  IO.println "| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |"
  IO.println "|---|---|---|---|---|---|"
  for w in ← rows.get do
    IO.println s!"| `{w.routine}` | {w.quantity} | {w.count} | {short w.error} | {short w.estimate} | \
      {short w.ratio} |"
  return 0

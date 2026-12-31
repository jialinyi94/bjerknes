import Bjerknes.Column.Enclosure

/-!
# Compare the Fortran output with the proved bounds

Usage: `lake env lean --run compare/Compare.lean CASE.in...`, with `CASE.out` next to each input.
The file formats are described in `fortran/driver.F90`.

For each number, the error is the distance from the Fortran value to the far end of the bounds.
By `Input.enclosures_spec` and `Bounds.Encloses.abs_sub_le` it is at least the true difference
between the Fortran value and the real-valued definition. The program fails if an error exceeds
twice a rounding estimate made from the input alone, or if a number is missing.

The estimate follows the operations of the Fortran code to first order. It is not proved, and
only decides pass or fail.
-/

open Bjerknes.Column Bjerknes.Numeric

/-- The exact value of a finite binary64 number given by its bits. -/
def ofBits (b : UInt64) : Option ℚ :=
  let e := ((b >>> 52) &&& 0x7ff).toNat
  let m := (b &&& 0xfffffffffffff).toNat
  let s : ℚ := if b >>> 63 == 1 then -1 else 1
  if e == 0x7ff then none
  else if e == 0 then some (s * m / 2 ^ 1074)
  else if 1075 ≤ e then some (s * (m + 2 ^ 52 : ℕ) * 2 ^ (e - 1075))
  else some (s * (m + 2 ^ 52 : ℕ) / 2 ^ (1075 - e))

def parseHex (w : String) : Option ℚ := do
  guard (w.length == 16)
  let n ← w.toList.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - 48)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none
    return 16 * n + d
  ofBits (UInt64.ofNat n)

def toFloat (q : ℚ) : Float :=
  -- Scale first, since numerator and denominator can exceed the range of `Float`.
  let shift := 80 + (q.den.log2 - q.num.natAbs.log2)
  (Float.ofInt (q * 2 ^ shift).floor).scaleB (-(shift : ℕ))

/-- Three significant digits. -/
def short (x : Float) : String :=
  if x == 0 then "0" else
    let e := x.log10.floor
    let m := (x / (10 : Float) ^ e * 100).round / 100
    s!"{(toString m).take 4}e{e.toInt64}"

structure Worst where
  count : Nat := 0
  absolute : Float := 0
  relative : Float := 0
  /-- Largest ratio of the error to the rounding estimate. -/
  ratio : Float := 0

def quantities : List String :=
  ["presh", "delp", "delta", "alpha", "rtgr", "presf", "phih", "phif"]

/-- Rounding estimates for one column, from the operations in `gphpre.F90` and `gpgeo.F90`. -/
structure Estimate where
  presh : Nat → Float
  delp : Nat → Float
  delta : Nat → Float
  alpha : Nat → Float
  rtgr : Nat → Float
  presf : Nat → Float
  phih : Nat → Float
  phif : Nat → Float

def estimate (x : Input) (mean : Bool) (e : Input.Enclosures) : Estimate := Id.run do
  let u : Float := 1.1102230246251565e-16
  let special (i : Nat) : Bool := i == 0 && x.p 0 ≤ x.toppres
  let p := (Array.range (x.n + 1)).map fun k => toFloat (x.p k)
  -- Surface pressure is an input. Elsewhere: one product and one sum.
  let ep := (Array.range (x.n + 1)).map fun k =>
    if k == x.n then 0 else 2 * u * (toFloat |x.A k| + toFloat |x.B k * x.ps|)
  let layers := Array.range x.n
  let Δp := layers.map fun i => p[i + 1]! - p[i]!
  let eΔ := layers.map fun i => ep[i + 1]! + ep[i]! + u * Δp[i]!
  let δ := layers.map fun i => toFloat (e.delta i).lo
  let α := layers.map fun i => toFloat (e.alpha i).lo
  -- Reciprocal, product and logarithm.
  let eδ := layers.map fun i =>
    (if special i then 0 else ep[i]! / p[i]!) + ep[i + 1]! / p[i + 1]! + 3 * u + 2 * u * δ[i]!
  let eα := layers.map fun i =>
    if special i then 0
    else (1 - α[i]!) * (ep[i]! / p[i]! + eδ[i]! / δ[i]! + eΔ[i]! / Δp[i]! + 3 * u) + u
  let eρ := layers.map fun i =>
    let ΔB := toFloat (x.B (i + 1) - x.B i)
    let r := toFloat (e.rtgr i).lo
    let own := r.abs * (eΔ[i]! / Δp[i]! + 3 * u) + u * ΔB / Δp[i]!
    if special i then own
    else
      let a := toFloat (x.A (i + 1) * x.B i)
      let b := toFloat (x.A i * x.B (i + 1))
      let g := δ[i]! / Δp[i]!
      let c := (a - b).abs
      own + g / Δp[i]! * (2 * u * (a.abs + b.abs)
        + c * (eδ[i]! / δ[i]! + eΔ[i]! / Δp[i]! + 3 * u))
  let eP := layers.map fun i =>
    if mean then (ep[i]! + ep[i + 1]!) / 2 + u * (p[i]! + p[i + 1]!)
    else toFloat (x.p (i + 1)) * (-α[i]!).exp * (ep[i + 1]! / p[i + 1]! + eα[i]! + 3 * u)
  let RT := layers.map fun i => toFloat (x.R * x.T i)
  let mut eφ := (Array.replicate (x.n + 1) (0 : Float))
  for j in layers do
    let i := x.n - 1 - j
    let φ := toFloat (e.half i).hi
    eφ := eφ.set! i (eφ[i + 1]! + RT[i]! * (eδ[i]! + 2 * u * δ[i]!) + u * φ.abs)
  let eψ := layers.map fun i =>
    eφ[i + 1]! + RT[i]! * (eα[i]! + 2 * u * α[i]!) + u * (toFloat (e.layer i).hi).abs
  return ⟨(ep[·]!), (eΔ[·]!), (eδ[·]!), (eα[·]!), (eρ[·]!), (eP[·]!), (eφ[·]!), (eψ[·]!)⟩

/-- Relative error of a layer pressure `v` against `exp (-α) * below`, from logarithms:
`log (exact / v) = log (below / v) - α`. -/
def expError (prec terms : Nat) (α : Bounds) (below v : ℚ) : ℚ :=
  ((Bounds.log prec terms (below / v)).add (α.scale (-1))).distance 0

def compareCase (path : System.FilePath) (worst : Std.HashMap String Worst) :
    IO (Std.HashMap String Worst) := do
  let fail {β : Type} (m : String) : IO β := throw (.userError s!"{path}: {m}")
  let words := ((← IO.FS.readFile path).split Char.isWhitespace).toStringList.filter (· ≠ "")
  let (n, columns, mean, rest) ← match words with
    | a :: b :: c :: rest => match a.toNat?, b.toNat?, c.toNat? with
      | some a, some b, some c => pure (a, b, c == 1, rest)
      | _, _, _ => fail "bad header"
    | _ => fail "bad header"
  let some q := rest.toArray.mapM parseHex | fail "bad number in the input"
  unless q.size == 3 + 2 * (n + 1) + columns * (n + 2) do fail "wrong number of inputs"
  let mut out : Std.HashMap (String × Nat × Nat) ℚ := {}
  for line in ← IO.FS.lines (path.withExtension "out") do
    match (line.split ' ').toStringList with
    | [name, c, k, h] =>
      let some c := c.toNat? | fail line
      let some k := k.toNat? | fail line
      let some v := parseHex h | fail line
      if out.contains (name, c, k) then fail s!"repeated: {line}"
      out := out.insert (name, c, k) v
    | _ => fail s!"unexpected line: {line}"
  unless out.size == columns * (2 * (n + 1) + 6 * n) do fail "wrong number of outputs"
  let mut worst := worst
  for c in [0:columns] do
    let start := 3 + 2 * (n + 1) + c * (n + 2)
    let x : Input :=
      { n, toppres := q[0]!, alphaTop := q[1]!, R := q[2]!
        ps := q[start]!, phis := q[start + 1]!
        A := fun k => q[3 + k]!, B := fun k => q[3 + (n + 1) + k]!
        T := fun i => q[start + 2 + i]! }
    unless decide x.Valid do fail s!"column {c + 1} does not satisfy `Input.Valid`"
    let prec := 128
    let terms := 42
    let e := x.enclosures prec terms
    let est := estimate x mean e
    -- Fortran numbers layers from 1: layer `i` is level `i + 1`.
    let value (name : String) (level : Nat) : IO ℚ := match out[(name, c + 1, level)]? with
      | some v => pure v
      | none => fail s!"missing: {name} {c + 1} {level}"
    let mut rows : Array (String × ℚ × ℚ × Float) := #[]
    for k in [0:n + 1] do
      rows := rows.push ("presh", (Bounds.exact (x.p k)).distance (← value "presh" k), x.p k,
        est.presh k)
      rows := rows.push ("phih", (e.half k).distance (← value "phih" k), (e.half k).lo, est.phih k)
    for i in [0:n] do
      let level := i + 1
      rows := rows.push ("delp", (Bounds.exact (x.p (i + 1) - x.p i)).distance
        (← value "delp" level), x.p (i + 1) - x.p i, est.delp i)
      rows := rows.push ("delta", (e.delta i).distance (← value "delta" level), (e.delta i).lo,
        est.delta i)
      rows := rows.push ("alpha", (e.alpha i).distance (← value "alpha" level), (e.alpha i).lo,
        est.alpha i)
      rows := rows.push ("rtgr", (e.rtgr i).distance (← value "rtgr" level), (e.rtgr i).lo,
        est.rtgr i)
      rows := rows.push ("phif", (e.layer i).distance (← value "phif" level), (e.layer i).lo,
        est.phif i)
      let v ← value "presf" level
      if mean then
        let m := (x.p i + x.p (i + 1)) / 2
        rows := rows.push ("presf", (Bounds.exact m).distance v, m, est.presf i)
      else
        unless 0 < v && v ≤ x.p (i + 1) do fail s!"presf {c + 1} {level} is out of range"
        rows := rows.push ("presf", v * expError prec terms (e.alpha i) (x.p (i + 1)) v, v,
          est.presf i)
    for (name, error, size, bound) in rows do
      let err := toFloat error
      -- An error of zero passes even where the estimate is zero, as for the inputs.
      let ratio := if error == 0 then 0 else err / bound
      unless ratio ≤ 2 do
        fail s!"{name}, column {c + 1}: error {short err} is {short ratio} times the estimate"
      let w := worst.getD name {}
      worst := worst.insert name
        { count := w.count + 1
          absolute := max w.absolute err
          relative := if size == 0 then w.relative else max w.relative (err / toFloat |size|)
          ratio := max w.ratio ratio }
  return worst

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "no cases given"
    return 1
  let mut worst : Std.HashMap String Worst := {}
  for a in args do
    worst ← compareCase a worst
  IO.println s!"{args.length} cases, all within twice the rounding estimate.\n"
  IO.println "| Quantity | Numbers | Largest error | Largest relative error | Error / estimate |"
  IO.println "|---|---|---|---|---|"
  for name in quantities do
    let w := worst.getD name {}
    IO.println s!"| `{name}` | {w.count} | {short w.absolute} | {short w.relative} | {short w.ratio} |"
  return 0

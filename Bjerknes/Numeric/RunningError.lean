module

public import Bjerknes.Numeric.CloudFormulas
public import Bjerknes.Numeric.Comparison

/-!
# Numbers that carry an estimate of the rounding error

`Approx` is a number with 200 binary digits after the point, together with an estimate of the error that a Fortran
program makes when it computes the same number: what rounding adds in each operation, and what comes from the numbers
before, to first order. The programs that compare Fortran output with the definitions use it where a routine has many
steps. The estimates are not proved, and no proof uses this file.
-/

@[expose] public section

namespace Bjerknes.Numeric

structure Approx where
  val : Fix
  err : Float := 0
deriving Inhabited

namespace Approx

/-- The absolute value, rounded. -/
def size (x : Fix) : Float :=
  let n := x.raw.natAbs
  let s := n.log2 - 60
  (Float.ofNat (n >>> s)).scaleB ((s : Int) - 200)

/-- A result, with the error `e` from the numbers before and `k` roundings. -/
def round (x : Fix) (e : Float) (k : Float := 1) : Approx := ⟨x, e + k * u * size x⟩

instance : Add Approx := ⟨fun a b => round (a.val + b.val) (a.err + b.err)⟩
instance : Sub Approx := ⟨fun a b => round (a.val - b.val) (a.err + b.err)⟩
instance : Neg Approx := ⟨fun a => ⟨-a.val, a.err⟩⟩
instance : Mul Approx := ⟨fun a b => round (a.val * b.val) (size a.val * b.err + size b.val * a.err + a.err * b.err)⟩
instance : Div Approx := ⟨fun a b =>
  let q := a.val / b.val
  round q ((a.err + size q * b.err) / (size b.val - b.err).abs)⟩
instance (n : Nat) : OfNat Approx n := ⟨⟨Fix.ofInt n, 0⟩⟩
/-- A number of the Fortran, without error. -/
def exact (x : ℚ) : Approx := ⟨dec x, 0⟩
/-- A constant that the Fortran rounds. -/
def lit (x : ℚ) : Approx := round (dec x) 0 2
instance : LT Approx := ⟨fun a b => a.val < b.val⟩
instance : LE Approx := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Approx) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Approx) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
/-- The larger number. The other matters only if the errors can change the order. -/
def max (a b : Approx) : Approx :=
  let (a, b) := if a < b then (b, a) else (a, b)
  if a.err + b.err < size (a.val - b.val) then a else ⟨a.val, Max.max a.err b.err⟩
def min (a b : Approx) : Approx := -(max (-a) (-b))
def exp (a : Approx) : Approx :=
  -- Below -200 the result does not matter beside 1.
  if a.val < Fix.ofInt (-200) then ⟨0, 1e-80⟩ else
    let y := Fix.exp a.val
    round y (1.1 * size y * a.err) 2
def sqrt (a : Approx) : Approx :=
  let y := Fix.sqrt (most a.val 0)
  round y (if size a.val ≤ 2 * a.err then (3 * a.err).sqrt else a.err / size y)
def log (a : Approx) : Approx := round (Fix.log a.val) (1.1 * a.err / size a.val) 2
/-- `a ^ b` for `a` between 0 and `e`, and `b` between 0 and 1. -/
def power (a : Approx) (b : ℚ) : Approx :=
  let y := Fix.exp (Fix.log a.val * dec b)
  round y (1.25 * toFloat b * size y * a.err / size a.val) 4

/-- `a ^ b` for positive `a` and any `b`. `Fix.log` is for numbers up to `e`. -/
def anyPower (a : Approx) (b : ℚ) : Approx :=
  let log := if a.val ≤ 1 then Fix.log a.val else -Fix.log (1 / a.val)
  let y := Fix.exp (log * dec b)
  round y (1.25 * (toFloat b).abs * size y * a.err / size a.val) 4

/-- The solution of a tridiagonal system by elimination from the top down. -/
def tridiagonal (layers : ℕ) (sub diag sup y : ℕ → Approx) : Array Approx := Id.run do
  let mut (pivots, values) := (#[diag 0], #[y 0 / diag 0])
  for k in List.range' 1 (layers - 1) do
    let pivot := diag k - sub k * (sup (k - 1) / pivots[k - 1]!)
    values := values.push ((y k - sub k * values[k - 1]!) / pivot)
    pivots := pivots.push pivot
  let mut x := values
  for i in List.range' 1 (layers - 1) do
    let k := layers - 1 - i
    x := x.set! k (values[k]! - sup k / pivots[k]! * x[k + 1]!)
  return x

/-! ### Formulas of the convection scheme -/

/-- `liquidPart` of `Saturation.lean`. Above 0 °C the Fortran gives exactly 1, with a mix down to -38 °C or -23 °C, and
below exactly 0. -/
def liquid (T : Approx) (width : ℚ := 38) : Approx :=
  if lit 273.16 < T then 1 else if T < lit (273.16 - width) then 0 else
  let x := (max (lit (273.16 - width)) (min (lit 273.16) T) - lit (273.16 - width)) / exact width
  min 1 (x * x)

/-- One step of `ConvectiveAdjustment.lean`. The result also says whether vapour condenses. -/
def adjustStep (e₀ r Lv Ls p : Approx) (l : Approx → Approx) (y : Approx × Approx) : (Approx × Approx) × Bool :=
  let (T, q) := y
  let w := l T
  let (v, i) := (T - lit 32.19, T - lit (-0.7))
  let over := w * exp (lit 17.502 * (T - lit 273.16) / v) + (1 - w) * exp (lit 22.587 * (T - lit 273.16) / i)
  let x := min (exact (1 / 2)) (e₀ * over / p)
  let z := 1 - r * x
  let slope := w * (lit (17.502 * (273.16 - 32.19)) * Lv / (v * v))
    + (1 - w) * (lit (22.587 * (273.16 + 0.7)) * Ls / (i * i))
  let d := (q * (z * z) - x * z) / (z * z + x * slope)
  ((T + (w * Lv + (1 - w) * Ls) * d, q - d), 0 < d)

/-- `condense` of `ConvectiveAdjustment.lean`, with the mix down to -38 °C. The result also says whether vapour
condenses. Within a step the effects of one error of temperature or humidity partly cancel, so they are computed from
small changes of the two numbers, not operation by operation. -/
def condense (e₀ r Lv Ls p : Approx) (y : Approx × Approx) : (Approx × Approx) × Bool :=
  let run (T q : Fix) : (Approx × Approx) × Bool :=
    let (y, condenses) := adjustStep e₀ r Lv Ls p liquid (⟨T, 0⟩, ⟨q, 0⟩)
    if condenses then ((adjustStep e₀ r Lv Ls p liquid y).1, true) else ((⟨T, 0⟩, ⟨q, 0⟩), false)
  let (T, q) := (y.1.val, y.2.val)
  let ((T', q'), condenses) := run T q
  if !condenses then (y, false) else
  let δ := dec (1 / 2 ^ 80)
  let change (a : (Approx × Approx) × Bool) := (size (a.1.1.val - T'.val) / size δ, size (a.1.2.val - q'.val) / size δ)
  let worst (a b : Float × Float) := (Max.max a.1 b.1, Max.max a.2 b.2)
  let byT := worst (change (run (T + δ) q)) (change (run (T - δ) q))
  let byq := worst (change (run T (q + δ))) (change (run T (q - δ)))
  ((⟨T'.val, T'.err + 1.1 * (byT.1 * y.1.err + byq.1 * y.2.err)⟩,
    ⟨q'.val, q'.err + 1.1 * (byT.2 * y.1.err + byq.2 * y.2.err)⟩), true)

end Approx

end Bjerknes.Numeric

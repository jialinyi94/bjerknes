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
/-- `a ^ 0.2` for `a` between 0 and 1. -/
def fifthRoot (a : Approx) : Approx :=
  let y := Fix.exp (Fix.log a.val / 5)
  round y (size y * a.err / (4 * size a.val)) 4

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

end Approx

end Bjerknes.Numeric

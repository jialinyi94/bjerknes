module

public import Bjerknes.Numeric.LogBounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rational intervals that enclose real numbers

`b.Encloses x` says that the real number `x` lies between the rational ends of `b`. Each operation
comes with a proof that it preserves enclosure.
-/

@[expose] public section

namespace Bjerknes.Numeric

/-- A pair of rational bounds. -/
structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving Inhabited

namespace Bounds

/-- The real number `x` lies within the bounds. -/
def Encloses (b : Bounds) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ b.hi

/-- The bounds of a known rational number. -/
def exact (q : ℚ) : Bounds := ⟨q, q⟩

def add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Multiplication by a known rational number of either sign. -/
def scale (q : ℚ) (b : Bounds) : Bounds :=
  if 0 ≤ q then ⟨q * b.lo, q * b.hi⟩ else ⟨q * b.hi, q * b.lo⟩

/-- Bounds for `log r`, for `1 ≤ r`. -/
def log (prec terms : ℕ) (r : ℚ) : Bounds :=
  let b := logBounds prec terms r
  ⟨b.1, b.2⟩

/-- The largest distance from `v` to a point within the bounds. -/
def distance (b : Bounds) (v : ℚ) : ℚ := max (v - b.lo) (b.hi - v)

variable {a b : Bounds} {x y : ℝ}

theorem encloses_exact (q : ℚ) : (exact q).Encloses q := ⟨le_rfl, le_rfl⟩

theorem Encloses.add (hx : a.Encloses x) (hy : b.Encloses y) : (a.add b).Encloses (x + y) := by
  unfold Encloses Bounds.add at *
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Encloses.scale (q : ℚ) (hx : b.Encloses x) : (b.scale q).Encloses (q * x) := by
  unfold Encloses Bounds.scale at *
  split_ifs with hq
  · have : (0 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hx.1 this, mul_le_mul_of_nonneg_left hx.2 this⟩
  · have : (q : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hq).le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hx.2 this, mul_le_mul_of_nonpos_left hx.1 this⟩

theorem encloses_log (prec terms : ℕ) {r : ℚ} (hr : 1 ≤ r) :
    (log prec terms r).Encloses (Real.log r) :=
  logBounds_spec prec terms hr

/-- `distance` bounds the true distance from above. -/
theorem Encloses.abs_sub_le (hx : b.Encloses x) (v : ℚ) : |(v : ℝ) - x| ≤ b.distance v := by
  unfold distance
  push_cast
  rw [abs_le]
  constructor
  · linarith [hx.2, le_max_right ((v : ℝ) - b.lo) (b.hi - v)]
  · linarith [hx.1, le_max_left ((v : ℝ) - b.lo) (b.hi - v)]

/-- Bounds for a finite sum. -/
def sum (s : Finset ℕ) (f : ℕ → Bounds) : Bounds := ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem encloses_sum {s : Finset ℕ} {f : ℕ → Bounds} {g : ℕ → ℝ}
    (h : ∀ i ∈ s, (f i).Encloses (g i)) : (sum s f).Encloses (∑ i ∈ s, g i) := by
  unfold Encloses sum
  push_cast
  exact ⟨Finset.sum_le_sum fun i hi => (h i hi).1, Finset.sum_le_sum fun i hi => (h i hi).2⟩

end Bounds

/-- The values `f 0, ..., f (n - 1)`, computed once. -/
def table {β : Type*} (n : ℕ) (f : ℕ → β) : Array β := (Array.range n).map f

/-- Look a value up in `table n f`, or compute it if it is not there. -/
def lookup {β : Type*} (t : Array β) (f : ℕ → β) (i : ℕ) : β :=
  if h : i < t.size then t[i] else f i

@[simp] theorem lookup_table {β : Type*} (n : ℕ) (f : ℕ → β) : lookup (table n f) f = f := by
  funext i
  simp [lookup, table]

end Bjerknes.Numeric

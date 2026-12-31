module

import Bjerknes.Numeric.LogBounds

/-!
# Example: bounds for `log 2` and for a ratio typical of thin model layers
-/

open Bjerknes.Numeric

/-- The hypothesis of `logBounds_spec` holds here, and the bounds pin down 30 digits. -/
example : (0.693147180559945309417232121458 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.693147180559945309417232121459 := by
  have h := logBounds_spec 128 42 (r := 2) (by norm_num)
  have lo : (0.693147180559945309417232121458 : ℚ) < (logBounds 128 42 2).1 := by decide +kernel
  have hi : (logBounds 128 42 2).2 < (0.693147180559945309417232121459 : ℚ) := by decide +kernel
  have lo' := (Rat.cast_lt (K := ℝ)).2 lo
  have hi' := (Rat.cast_lt (K := ℝ)).2 hi
  push_cast at h lo' hi'
  exact ⟨lo'.trans_le h.1, h.2.trans_lt hi'⟩

/-- The two bounds differ by less than `2 ^ (-120)`. -/
example : (logBounds 128 42 (1002 / 1000)).2 - (logBounds 128 42 (1002 / 1000)).1
    < 1 / 2 ^ 120 := by decide +kernel

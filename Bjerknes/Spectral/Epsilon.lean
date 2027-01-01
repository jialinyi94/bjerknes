module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The coefficients of the recurrence for the Legendre functions

`ε m n` appears in the product of a Legendre function with the sine of latitude, in its derivative, and in
the implicit Coriolis terms.
-/

@[expose] public section

namespace Bjerknes.Spectral

/-- `REPSNM` (`PRE_SULEG`) and `ZEPSI` (`SPCIMPFINIT`). `PREPSNM` takes the values for one `m` and sets those for
`n < m` to zero. They are never used. -/
noncomputable def epsilon (m n : ℕ) : ℝ := √(((n : ℝ) ^ 2 - m ^ 2) / (4 * n ^ 2 - 1))

variable {m n : ℕ}

@[simp] theorem epsilon_self (m : ℕ) : epsilon m m = 0 := by simp [epsilon]

theorem four_mul_sq_sub_one_pos (hn : 0 < n) : (0 : ℝ) < 4 * n ^ 2 - 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem epsilon_pos (h : m < n) : 0 < epsilon m n := by
  have : (m : ℝ) < n := by exact_mod_cast h
  exact Real.sqrt_pos.2 (div_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    (four_mul_sq_sub_one_pos (by omega)))

theorem epsilon_sq (h : m ≤ n) (hn : 0 < n) : epsilon m n ^ 2 = ((n : ℝ) ^ 2 - m ^ 2) / (4 * n ^ 2 - 1) := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Real.sq_sqrt (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    (four_mul_sq_sub_one_pos hn).le)

/-- The relation between neighbours on which the derivative formula rests. -/
theorem epsilon_succ_sq (h : m ≤ n) :
    (2 * n + 3) * epsilon m (n + 1) ^ 2 = (2 * n - 1) * epsilon m n ^ 2 + 1 := by
  have h₁ : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have h₂ : (2 * n + 3 : ℝ) ≠ 0 := by positivity
  rw [epsilon_sq (by omega) (by omega), show (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) = (2 * n + 1) * (2 * n + 3) by
    push_cast; ring]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by omega
    norm_num
  · have h₃ : (2 * n - 1 : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [epsilon_sq h hn, show (4 * (n : ℝ) ^ 2 - 1) = (2 * n - 1) * (2 * n + 1) by ring]
    push_cast
    field_simp
    ring

end Bjerknes.Spectral

module

import Bjerknes.Spectral.LegendreProgram

/-!
# Examples for the Legendre functions
-/

open Bjerknes.Spectral

namespace BjerknesTest.Legendre

/-- The degree 2 function of order 0 is `√5 (3 μ² - 1) / 2`. -/
example (μ : ℝ) : legendre 0 2 μ = √5 * (3 * μ ^ 2 - 1) / 2 := by
  rw [legendre_order_zero]
  norm_num [bonnet]
  ring

/-- Order 1, degree 1. -/
example (μ : ℝ) : legendre 1 1 μ = √(3 / 2) * √(1 - μ ^ 2) := by
  rw [legendre_zero]
  norm_num [legendreScale]

/-- Two different functions of order 3 are orthogonal. -/
example : (∫ μ in (-1)..1, legendre 3 4 μ * legendre 3 6 μ) / 2 = 0 :=
  integral_legendre_mul (by norm_num) (by norm_num)

/-- The mean of the square is 1. -/
example : (∫ μ in (-1)..1, legendre 3 4 μ * legendre 3 4 μ) / 2 = 1 := by
  rw [integral_legendre_mul (by norm_num) (by norm_num), ite_eq_left rfl]

/-- On the equator the function of order 2 and degree 6 follows from degrees 2 and 4. -/
example : legendre 2 6 0 = ((0 * 0 - supolfD 2 4) * legendre 2 4 0 - supolfC 2 2 * legendre 2 2 0) / supolfC 2 4 :=
  legendre_step (n := 4) (by norm_num) 0

/-- Without `m ≤ b` the orthonormality fails: below the order the functions are zero. -/
example : (∫ μ in (-1)..1, legendre 1 0 μ * legendre 1 0 μ) / 2 ≠ 1 := by
  simp [legendre_of_lt (m := 1) (n := 0) one_pos]

end BjerknesTest.Legendre

module

import Bjerknes.Column.TwoLevels
import Bjerknes.Dynamics.ImplicitCoriolis

/-!
# Examples: the implicit system with Coriolis terms
-/

open Bjerknes.Column Bjerknes.Dynamics Finset

namespace BjerknesTest.ImplicitCoriolis

noncomputable def p (j : ℕ) : ℝ := if j = 0 then 1 / 2 else 3 / 2

/-- With the two-layer matrix of OpenIFS (`κ = 2/7`, other constants 1), the system has exactly one
solution for every rotation `f`, zonal wavenumber `m`, truncation `N`, radius `a`, time step and
right-hand side. -/
example (f a step : ℝ) (m N : ℕ) (RZ RD : ℕ → Fin 2 → ℂ) :
    ∃! X : (ℕ → Fin 2 → ℂ) × (ℕ → Fin 2 → ℂ),
      Solves f m N (fun n => step ^ 2 * (-(n * (n + 1)) / a ^ 2))
        (siMatrix 2 twoLevelMatrix 1 (2 / 7) 1 2 (fun _ => 2) (fun _ => 1) p) RZ RD X.1 X.2 ∧
      ∀ n ∉ Icc (max m 1) N, X.1 n = 0 ∧ X.2 n = 0 := by
  refine existsUnique_solution (W := fun k : Fin 2 => layerWeight 2 twoLevelMatrix (fun _ => 2) (fun _ => 1) k)
    (fun k => ?_) (fun n => ?_) (siMatrix_form_nonneg fun D => ?_) RZ RD
  · fin_cases k <;> norm_num [layerWeight, twoLevelMatrix]
  · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg _))
  · norm_num [layerWeight, siOperator, siGeopotential, siTemperature, siPressure, integralBelow,
      integralAbove, sum_range_succ, twoLevelMatrix, p]
    nlinarith [sq_nonneg (D 0 + D 1), sq_nonneg (D 0 - D 1), sq_nonneg (D 0), sq_nonneg (D 1)]

/-- The coupling is not zero: for `m = 1` it links the wavenumbers 1 and 2. -/
example : coriolisPlus 1 1 1 ≠ 0 := by
  have : Bjerknes.Spectral.epsilon 1 2 ≠ 0 := by
    rw [Bjerknes.Spectral.epsilon, Real.sqrt_ne_zero (by norm_num)]
    norm_num
  simpa [coriolisPlus, plusOf] using this

end BjerknesTest.ImplicitCoriolis

module

import Bjerknes.Column.TwoLevels
import Mathlib.Tactic.IntervalCases

/-!
# Examples: integral operators

The theorems of `Bjerknes.Column.VerticalOperator`, applied to layer sums with half of each layer
on either side, and the two-layer operator of OpenIFS applied to actual layer values.
-/

open Bjerknes.Column Finset

namespace BjerknesTest.VerticalOperator

/-- Energy conversion is exact for the layer sums: the condition is met with three layers. -/
example (phis : ℝ) :=
  (energy_conversion_iff (n := 3) (M := layerAbove fun _ => 1 / 2) (R := 287) (phis := phis)
    (r := fun _ => 1) (δ := fun _ => 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2
    (layerAbove_integratesByParts 3)

/-- The stored-energy identity holds for the layer sums, with two layers of 500 hPa whose
pressures are 250 and 750 hPa. All hypotheses are met. -/
example (phis : ℝ) :=
  (operator_energy_identity_iff (n := 2) (M := layerAbove fun _ => 1 / 2) (R := 287)
    (phis := phis) (ps := 100000) (r := fun _ => 1) (p := fun i => 25000 + 50000 * i)
    (dp := fun _ => 50000) (by norm_num) (by norm_num) (fun i _ => by positivity) (by norm_num)
    (by norm_num [integralAbove, sum_range_succ, layerAbove])).2 fun j hj => by
      interval_cases j <;> norm_num [sum_range_succ, layerAbove]

/-- `GPGEO` of version 1 as a sum over the layers below. -/
example (phis : ℝ) (T α : ℕ → ℝ) :=
  layerGeopotential_eq_sum (n := 3) (i := 1) (R := 287) (phis := phis) (T := T) (δ := fun _ => 1)
    (α := α) (by norm_num) one_ne_zero

/-- The two-layer operator on a constant: the exact integral of 1 is the height itself. -/
example : ∃ c b : Fin 4 → ℝ, IsProjectedIntegral c b ∧
    spline b (1 / 4) = 1 / 4 ∧ spline b (3 / 4) = 3 / 4 ∧ spline b 1 = 1 := by
  obtain ⟨c, b, h0, h1, hc0, hc1, hb⟩ := exists_isProjectedIntegral 1 1
  have h := twoLevel_integral h0 h1 hb
  refine ⟨c, b, hb, ?_, ?_, ?_⟩
  · have := h 0 (by norm_num)
    norm_num [integralAbove, sum_range_succ, twoLevelPoint, twoLevelMatrix, hc0, hc1] at this
    simpa using this
  · have := h 1 (by norm_num)
    norm_num [integralAbove, sum_range_succ, twoLevelPoint, twoLevelMatrix, hc0, hc1] at this
    simpa using this
  · have := h 2 (by norm_num)
    norm_num [integralAbove, sum_range_succ, twoLevelPoint, twoLevelMatrix, hc0, hc1] at this
    simpa using this

/-- The energy conversion fails for the two-layer operator, here with the gas constant of air. -/
example (phis : ℝ) :=
  twoLevel_energy_conversion_fails (R := 287) (phis := phis) (δ := fun _ => 1) (by norm_num)
    (by norm_num)

/-- The stored-energy identity fails for the two-layer operator at 1000 hPa. -/
example (phis : ℝ) :=
  twoLevel_energy_identity_fails (R := 287) (phis := phis) (ps := 100000) (by norm_num)
    (by norm_num)

end BjerknesTest.VerticalOperator

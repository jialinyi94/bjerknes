module

import Bjerknes.Column.TwoLevels
import Bjerknes.Dynamics.SemiImplicitMatrix

/-!
# Examples: the semi-implicit matrix for two layers

`κ` is 2/7 as in OpenIFS, the other constants are 1, and both layers have thickness 1, so surface pressure is 2. The full-level
pressures 1/2 and 3/2 are those that the two-layer operator of OpenIFS gives.
-/

open Bjerknes.Column Bjerknes.Dynamics Finset

namespace BjerknesTest.SemiImplicitMatrix

noncomputable def p (j : ℕ) : ℝ := if j = 0 then 1 / 2 else 3 / 2

theorem p_ne (j : ℕ) : p j ≠ 0 := by unfold p; split_ifs <;> norm_num

/-- Half of each layer on either side: this operator integrates by parts. -/
noncomputable def half : ℕ → ℕ → ℝ := layerAbove fun _ => 1 / 2

/-- All hypotheses of `siOperator_nonneg` hold at once, for layer sums with equal halves. -/
example (D : ℕ → ℝ) : 0 ≤ ∑ k ∈ range 2, layerWeight 2 half (fun _ => 1) (fun _ => 1) k * D k
    * siOperator 2 half 1 (2 / 7) 1 2 (fun _ => 1) (fun _ => 1) p D k :=
  siOperator_nonneg (layerAbove_integratesByParts_iff.2 fun _ _ => rfl) zero_le_one (by norm_num) one_pos
    two_pos (fun j _ => p_ne j)
    (fun j hj => by interval_cases j <;> norm_num [layerWeight, half, layerAbove]) D

/-- The two-layer matrix of OpenIFS. -/
noncomputable def B : ℕ → ℕ → ℝ := fun k j =>
  siOperator 2 twoLevelMatrix 1 (2 / 7) 1 2 (fun _ => 2) (fun _ => 1) p (fun i => if i = j then 1 else 0) k

/-- `B` is not symmetric in the weights of the vertical integral. -/
example : layerWeight 2 twoLevelMatrix (fun _ => 2) (fun _ => 1) 0 * B 0 1
    ≠ layerWeight 2 twoLevelMatrix (fun _ => 2) (fun _ => 1) 1 * B 1 0 := by
  norm_num [B, layerWeight, siOperator, siGeopotential, siTemperature, siPressure, integralBelow,
    integralAbove, sum_range_succ, twoLevelMatrix, p]

/-- The system without Coriolis terms, with the two-layer matrix of OpenIFS, still has exactly one
solution for every `c ≤ 0`. -/
example {c : ℝ} (hc : c ≤ 0) :
    IsUnit (1 - c • siMatrix 2 twoLevelMatrix 1 (2 / 7) 1 2 (fun _ => 2) (fun _ => 1) p) := by
  refine isUnit_siSystem hc (fun j hj => ?_) fun D => ?_
  · interval_cases j <;> norm_num [layerWeight, twoLevelMatrix]
  · norm_num [layerWeight, siOperator, siGeopotential, siTemperature, siPressure, integralBelow,
      integralAbove, sum_range_succ, twoLevelMatrix, p]
    nlinarith [sq_nonneg (D 0 + D 1), sq_nonneg (D 0 - D 1), sq_nonneg (D 0), sq_nonneg (D 1)]

end BjerknesTest.SemiImplicitMatrix

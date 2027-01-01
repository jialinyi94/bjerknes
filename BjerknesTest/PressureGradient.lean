module

import Bjerknes.Column.PressureGradient
import Bjerknes.Column.TwoLevels

/-!
# Example: pressure gradient over a slope with the two-layer operator of OpenIFS

At `x = 0` surface pressure is 1000 hPa and falls by 1 Pa per metre, the ground rises by 1 m in 10 m,
and both layers warm by 1 K per km. The coefficients are computed as setup does: the half levels of
`BjerknesTest.Continuity`, rescaled and then integrated with the matrix.
-/

open Bjerknes.Column Finset

namespace BjerknesTest.PressureGradient

/-- `VDELB` after rescaling. -/
noncomputable def dB : ℕ → ℝ :=
  adjustedB 2 twoLevelMatrix (fun _ => 2) fun i => if i = 0 then 1 / 5 else 4 / 5

/-- `VDELA` after rescaling. -/
noncomputable def dA : ℕ → ℝ :=
  adjustedA 2 twoLevelMatrix (fun _ => 2) 101325 (fun i => if i = 0 then 20000 else -20000) dB

noncomputable def A : ℕ → ℝ := integralOfDiff 2 twoLevelMatrix (fun _ => 2) dA
noncomputable def B : ℕ → ℝ := integralOfDiff 2 twoLevelMatrix (fun _ => 2) dB

/-- A linear function of `x`. -/
def line (a b x : ℝ) : ℝ := a + b * x

theorem hasDerivAt_line (a b x : ℝ) : HasDerivAt (line a b) b x :=
  (((hasDerivAt_id x).const_mul b).const_add a).congr_deriv (mul_one b)

theorem dp_ne_zero {j : ℕ} (hj : j < 2) : thickness dA dB (line 100000 (-1) 0) j ≠ 0 := by
  interval_cases j <;>
    norm_num [thickness, dA, dB, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
      integralAbove, sum_range_succ, twoLevelMatrix, line]

theorem p_ne_zero {j : ℕ} (hj : j < 2) : thickness A B (line 100000 (-1) 0) j ≠ 0 := by
  interval_cases j <;>
    norm_num [thickness, A, B, dA, dB, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
      integralAbove, sum_range_succ, twoLevelMatrix, line]

/-- All hypotheses of `pressureGradient_eq` are met, here at the lower level. -/
example :=
  pressureGradient_eq (n := 2) (M := twoLevelMatrix) (r := fun _ => 2) (R := 287) (k := 1)
    (hasDerivAt_line 100000 (-1) 0) (hasDerivAt_line 0 (9.8 / 10) 0)
    (T := fun j => line (250 + 30 * j) (1 / 1000)) (fun _ _ => hasDerivAt_line _ _ 0)
    (fun _ h => dp_ne_zero h) (fun _ h => p_ne_zero h) one_lt_two

/-- The gradient of `LNPR` is not zero, so the term with `COEFD` is needed. -/
example : deltaCoefficient dB B (thickness dA dB 100000) (thickness A B 100000) 1 ≠ 0 := by
  norm_num [deltaCoefficient, levelRtgr, levelDelta, thickness, A, B, dA, dB, adjustedA,
    adjustmentFactor, adjustedB, integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix]

end BjerknesTest.PressureGradient

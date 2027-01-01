module

import Bjerknes.Column.PressureGradient
import Bjerknes.Column.TwoLevels

/-!
# Example: pressure gradient over a slope with the two-layer operator of OpenIFS

At `x = 0` surface pressure is 1000 hPa and falls by 1 Pa per metre, the ground rises by 1 m in 10 m,
and both layers warm by 1 K per km. The layer coefficients are those of `BjerknesTest.Continuity`
before rescaling; the theorem holds for any.
-/

open Bjerknes.Column

namespace BjerknesTest.PressureGradient

noncomputable def dA (i : ℕ) : ℝ := if i = 0 then 20000 else -20000
noncomputable def dB (i : ℕ) : ℝ := if i = 0 then 1 / 5 else 4 / 5
def A (_ : ℕ) : ℝ := 10000
noncomputable def B (i : ℕ) : ℝ := if i = 0 then 1 / 10 else 3 / 5

/-- A linear function of `x`. -/
def line (a b x : ℝ) : ℝ := a + b * x

theorem hasDerivAt_line (a b x : ℝ) : HasDerivAt (line a b) b x :=
  (((hasDerivAt_id x).const_mul b).const_add a).congr_deriv (mul_one b)

theorem dp_ne_zero (j : ℕ) : thickness dA dB (line 100000 (-1) 0) j ≠ 0 := by
  by_cases h : j = 0 <;> norm_num [thickness, dA, dB, line, h]

theorem p_ne_zero (j : ℕ) : thickness A B (line 100000 (-1) 0) j ≠ 0 := by
  by_cases h : j = 0 <;> norm_num [thickness, A, B, line, h]

/-- All hypotheses of `pressureGradient_eq` are met, here at the lower level. -/
example :=
  pressureGradient_eq (n := 2) (M := twoLevelMatrix) (r := fun _ => 2) (R := 287) (k := 1)
    (hasDerivAt_line 100000 (-1) 0) (hasDerivAt_line 0 (9.8 / 10) 0)
    (T := fun j => line (250 + 30 * j) (1 / 1000)) (fun _ _ => hasDerivAt_line _ _ 0)
    (fun j _ => dp_ne_zero j) (fun j _ => p_ne_zero j) one_lt_two

/-- In the lower layer the gradient of `LNPR` is not zero, so the term with `COEFD` is needed. In the
upper layer it is zero, because pressure at the top is zero and `LNPR` is always 2. -/
example : deltaCoefficient dB B (thickness dA dB 100000) (thickness A B 100000) 1 ≠ 0 := by
  norm_num [deltaCoefficient, levelRtgr, levelDelta, thickness, dA, dB, A, B]

end BjerknesTest.PressureGradient

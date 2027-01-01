module

import Bjerknes.Physics.VapourGrowth
import Mathlib.Tactic.NormNum

/-!
# Examples for ice crystals and snow that grow from vapour

The amounts are made up, so that the numbers are exact.
-/

open Bjerknes.Physics

namespace BjerknesTest.VapourGrowth

/-- From 1 to 8 in a step: 8 is 4 to the power 3/2, and 4 is 1 plus 2/3 of 9/2. -/
example : grownIce (9 / 2) 1 1 = 8 := by
  rw [grownIce, powerLaw, Real.one_rpow, show (1 + 2 / 3 * (9 / 2) * 1 : ℝ) = 8 ^ (2 / 3 : ℝ) by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num]
  exact Real.rpow_rpow_inv (by norm_num) (by norm_num)

example := grownIce_hasDerivAt (a := 9 / 2) (m := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
example : grownIce (9 / 2) 1 0 = 1 := grownIce_zero (by norm_num)
example : grownIce (9 / 2) (grownIce (9 / 2) 1 (1 / 2)) (1 / 2) = grownIce (9 / 2) 1 (1 / 2 + 1 / 2) :=
  grownIce_add (by norm_num) (by norm_num) (by norm_num)
example : 1 ≤ grownIce (9 / 2) 1 1 := le_grownIce (by norm_num) (by norm_num) (by norm_num)

example : (1 / 2 : ℝ) < (0.666 * 0 * 900 + (1 / 2) ^ (0.666 : ℝ)) ^ (1.5 : ℝ) :=
  lt_rounded le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- At the top of a cloud with few crystals the factor is a little more than 1/2. -/
example : topFactor (1 / 10) (1 / 2) = 11 / 20 := by norm_num [topFactor]
example := topFactor_mem (i := 1 / 10) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
example := iceGrowth_mem (b := 1 / 2) (a := 9 / 2) (m := 1) (t := 1) (w := 2) (f := 11 / 20) (by norm_num) (by norm_num)
  (by norm_num)

/-- 2 above saturation, of which fast growth takes 1. The layer is then at saturation, which has risen by 1. -/
example : snowGrowth 5 2 10 12 = 1 := by norm_num [snowGrowth]
example : 0 ≤ snowGrowth 5 2 10 12 := snowGrowth_nonneg (by norm_num) (by norm_num) (by norm_num)
example : 10 + (2 - 1) * snowGrowth 5 2 10 12 ≤ 12 - snowGrowth 5 2 10 12 :=
  snowGrowth_keeps_saturation (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- **With more warming than the limit assumes, the layer ends below saturation.** -/
example : 12 - snowGrowth 5 2 10 12 < 10 + (2.1 - 1) * snowGrowth 5 2 10 12 := by norm_num [snowGrowth]

end BjerknesTest.VapourGrowth

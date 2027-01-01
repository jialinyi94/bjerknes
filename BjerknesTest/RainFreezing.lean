module

import Bjerknes.Physics.RainFreezing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Examples for supercooled rain that freezes

With `γ` = 1 and `α` = 1: an amount of 1 warms the air by 1 K. The rates are made up.
-/

open Bjerknes.Physics

namespace BjerknesTest.RainFreezing

/-- At 0 °C nothing freezes. -/
example : frozen (1 / 2) 1 1 0 = 0 := by norm_num [frozen]

example : 0 ≤ frozen (1 / 2) 1 1 3 ∧ frozen (1 / 2) 1 1 3 ≤ 1 := frozen_mem (by norm_num)

/-- A slow rate: the air stays at or below 0 °C from any temperature. -/
example : ∀ x, 0 ≤ x → frozen (1 / 2) 1 1 x / 1 ≤ x := by
  rw [freezing_stops_iff (by norm_num) one_pos one_pos, one_mul, div_one]
  linarith [Real.exp_one_lt_three]

/-- **A rate twice as high: from some temperature the air ends above 0 °C.** -/
example : ¬ ∀ x, 0 ≤ x → frozen 1 1 1 x / 1 ≤ x := by
  rw [freezing_stops_iff (by norm_num) one_pos one_pos, one_mul, div_one, mul_one]
  linarith [Real.exp_one_gt_two]

end BjerknesTest.RainFreezing

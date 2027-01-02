module

import Bjerknes.Physics.WindDiffusion
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the mixing of the wind

The numbers are made up. The step is 1, and the program solves for 3/2.
-/

open Bjerknes.Physics Bjerknes.Dynamics Finset

namespace BjerknesTest.WindDiffusion

/-- Two layers of mass 1 with the winds 4 and 0 over ground at rest. -/
def wind : WindDiffusion ℚ where
  mass _ := 1
  mix _ := 2 / 3
  hills k := if k = 1 then 1 / 3 else 0
  mountains k := if k = 1 then 1 / 3 else 0
  before k := if k = 0 then 1 else 0
  push k := if k = 0 then -1 else 0
  old k := if k = 0 then 4 else 0
  ground := 0

theorem regular : wind.Regular 1 where
  mass _ _ := one_pos
  mix _ _ := by norm_num [wind]
  hills k _ := by simp only [wind]; split_ifs <;> norm_num
  mountains k _ := by simp only [wind]; split_ifs <;> norm_num

/-- The solution for the longer step is 16/7 and 4/7. -/
theorem new_zero : wind.new 1 (3 / 2 * 1) 0 = 16 / 7 := by
  norm_num [wind, WindDiffusion.new, elimination, backward, forward, pivot, WindDiffusion.sub, WindDiffusion.sup,
    WindDiffusion.diag, WindDiffusion.rhs, WindDiffusion.drag]

theorem new_one : wind.new 1 (3 / 2 * 1) 1 = 4 / 7 := by
  norm_num [wind, WindDiffusion.new, elimination, backward, forward, pivot, WindDiffusion.sub, WindDiffusion.sup,
    WindDiffusion.diag, WindDiffusion.rhs, WindDiffusion.drag]

example : |wind.new 1 (3 / 2 * 1) 1| ≤ 4 :=
  WindDiffusion.abs_new_le regular (by norm_num) (by norm_num [wind])
    (fun k hk => by interval_cases k <;> norm_num [wind]) le_rfl

/-- The wind in the upper layer is 1/3 of 4 and 2/3 of 16/7. -/
example : wind.last 1 1 (3 / 2) 0 = 20 / 7 := by
  rw [WindDiffusion.last_eq one_ne_zero (by norm_num), new_zero]
  norm_num [wind]

/-- The ground gets 8/21 and the small hills 4/21. -/
example : -∑ k ∈ range 2, wind.mass k * wind.mixing 1 1 (3 / 2) k = 8 / 21 + 4 / 21 := by
  rw [WindDiffusion.sum_mixing regular one_pos (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, WindDiffusion.stress, WindDiffusion.below, new_zero, new_one]
  norm_num [wind]

/-- One layer with the wind 1. Other processes take away 4/5 of it in the step. -/
def reversed : WindDiffusion ℚ where
  mass _ := 1
  mix _ := 2 / 3
  hills _ := 0
  mountains _ := 0
  before _ := -4 / 5
  push _ := 0
  old _ := 1
  ground := 0

theorem regular_reversed : reversed.Regular 0 where
  mass _ _ := one_pos
  mix _ _ := by norm_num [reversed]
  hills _ _ := le_rfl
  mountains _ _ := le_rfl

/-- **Friction with the ground makes the wind stronger and cools the layer**: 1/5 becomes 4/15. -/
theorem cooling : reversed.heating 0 1 (3 / 2) 0 = -7 / 450 := by
  norm_num [reversed, WindDiffusion.heating, WindDiffusion.first, WindDiffusion.last, WindDiffusion.tendency,
    WindDiffusion.new, elimination, backward, forward, pivot, WindDiffusion.sub, WindDiffusion.sup, WindDiffusion.diag,
    WindDiffusion.rhs, WindDiffusion.drag]

/-- The bound gives -1/30. -/
example : -1 / 30 ≤ reversed.heating 0 1 (3 / 2) 0 := by
  have h := WindDiffusion.le_sum_heating regular_reversed one_pos (show (1 : ℚ) / 2 < 3 / 2 by norm_num)
  have hx : reversed.new 0 (3 / 2 * 1) 0 = -1 / 10 := by
    norm_num [reversed, WindDiffusion.new, elimination, backward, forward, pivot, WindDiffusion.sub, WindDiffusion.sup,
      WindDiffusion.diag, WindDiffusion.rhs, WindDiffusion.drag]
  simp only [zero_add, sum_range_one, WindDiffusion.below, WindDiffusion.stress, hx] at h
  norm_num [reversed, WindDiffusion.drag] at h ⊢
  linarith

end BjerknesTest.WindDiffusion

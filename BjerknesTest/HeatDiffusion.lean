module

import Bjerknes.Physics.HeatDiffusion
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Examples for the mixing of heat and water
-/

open Bjerknes.Physics Bjerknes.Dynamics Finset

namespace BjerknesTest.HeatDiffusion

/-- Two layers with mixing and an updraught, whose air is moister than the lower layer. -/
def two : HeatDiffusion ℚ where
  mass _ := 1
  mix _ := 1
  lift _ := 1
  air _ := 4
  before _ := 0
  old k := if k = 0 then 0 else 3

theorem two_regular : two.Regular 1 :=
  ⟨fun _ _ => by norm_num [two], fun _ _ => by norm_num [two], fun _ _ => by norm_num [two]⟩

/-- Without a flux into the ground, the upper layer gets 7/4 and the lower one keeps 5/4. -/
example : two.new 1 1 0 0 = 7 / 4 ∧ two.new 1 1 0 1 = 5 / 4 := by
  norm_num [HeatDiffusion.new, elimination, backward, forward, pivot, HeatDiffusion.sub, HeatDiffusion.diag,
      HeatDiffusion.sup, HeatDiffusion.rhs, two]

example : two.new 1 1 0 0 = two.old 0 + 1 * two.before 0 + 1 * two.rate 1 0 (two.new 1 1 0) 0 :=
  HeatDiffusion.new_eq two_regular zero_le_one (by norm_num)

example : 1 ≤ pivot (two.sub 1) (two.diag 1 1) (two.sup 1 1) 1 := HeatDiffusion.one_le_pivot two_regular zero_le_one
    le_rfl

/-- The linear relation: each unit of flux into the ground takes 3/4 from the lower layer. -/
example : two.slope 1 1 = -3 / 4 ∧ two.new 1 1 (1 + 0) 1 = -3 / 4 * 1 + two.new 1 1 0 1 := by
  have h : two.slope 1 1 = -3 / 4 := by norm_num [HeatDiffusion.slope, pivot, HeatDiffusion.sub, HeatDiffusion.diag,
      HeatDiffusion.sup, two]
  exact ⟨h, by rw [HeatDiffusion.new_last, h]⟩

example : ∑ k ∈ range 2, two.mass k * two.tendency 1 1 2 (3 / 2) k = -1 :=
  HeatDiffusion.sum_tendency two_regular (by norm_num) (by norm_num)

example : two.last 1 0 2 (3 / 2) 0 = (1 - 1 / (3 / 2)) * two.old 0 + 1 / (3 / 2) * two.new 1 (3 / 2 * 2) 0 0 :=
  HeatDiffusion.last_eq (by norm_num) (by norm_num) 0

/-- Mixing alone keeps the water of both layers above 0. -/
example {k : ℕ} (hk : k ≤ 1) : 0 ≤ ({ two with lift := 0 } : HeatDiffusion ℚ).new 1 1 2 k := by
  refine HeatDiffusion.le_new_of_lift_eq_zero ⟨fun _ _ => by norm_num [two], fun _ _ => by norm_num [two], fun _ _ =>
      le_rfl⟩
    zero_le_one (fun _ _ => rfl) (fun j hj => ?_) hk
  interval_cases j <;> norm_num [two]

/-- With the updraught the water stays above 0 too, if the lower layer has 5: the updraught takes 4 from it. -/
example {k : ℕ} (hk : k ≤ 1) : 0 ≤ ({ two with old := fun _ => 5 } : HeatDiffusion ℚ).new 1 1 1 k := by
  refine HeatDiffusion.nonneg_new ⟨fun _ _ => by norm_num [two], fun _ _ => by norm_num [two], fun _ _ => by
      norm_num [two]⟩ zero_le_one (fun j hj => ?_) hk
  interval_cases j <;> norm_num [two]

/-- And so after the step. -/
example {k : ℕ} (hk : k ≤ 1) : 0 ≤ ({ two with lift := 0 } : HeatDiffusion ℚ).last 1 2 1 (3 / 2) k := by
  refine HeatDiffusion.le_last_of_lift_eq_zero
    ⟨fun _ _ => by norm_num [two], fun _ _ => by norm_num [two], fun _ _ => le_rfl⟩
    one_pos (by norm_num) (fun _ _ => rfl) (fun j _ => ?_) (fun j hj => ?_) hk
  · simp only [two]; split_ifs <;> norm_num
  · interval_cases j <;> norm_num [two]

/-- **Mixing can make water negative if other processes take away most of it.** They leave a tenth of the water of the
lower layer, but in the longer step they would take more than all of it. -/
def used : HeatDiffusion ℚ where
  mass _ := 1
  mix _ := 1
  lift _ := 0
  air _ := 0
  before k := if k = 0 then 0 else -9 / 10
  old k := if k = 0 then 0 else 1

example : used.old 1 + 1 * used.before 1 = 1 / 10 ∧ used.last 1 0 1 (3 / 2) 0 = -7 / 80 := by
  norm_num [HeatDiffusion.last, HeatDiffusion.tendency, HeatDiffusion.new, elimination, backward, forward, pivot,
    HeatDiffusion.sub, HeatDiffusion.diag, HeatDiffusion.sup, HeatDiffusion.rhs, used]

/-- **Updraughts can take more water from a layer than it has.** Here they are almost as strong as the program allows
for these masses, nothing mixes, the air above is dry, and the air of the updraught has a tenth more water than the
lower layer, as before the step. The solution is negative. -/
def dry : HeatDiffusion ℚ where
  mass k := if k = 0 then 6 else 5
  mix _ := 0
  lift _ := 24
  air _ := 11
  before _ := 0
  old k := if k = 0 then 0 else 10

example : dry.Regular 1 ∧ dry.new 1 1 0 1 = -14 / 25 := by
  refine ⟨⟨fun k _ => ?_, fun _ _ => le_rfl, fun _ _ => by norm_num [dry]⟩, ?_⟩
  · simp only [dry]; split_ifs <;> norm_num
  · norm_num [HeatDiffusion.new, elimination, backward, forward, pivot, HeatDiffusion.sub, HeatDiffusion.diag,
      HeatDiffusion.sup, HeatDiffusion.rhs, dry]

end BjerknesTest.HeatDiffusion

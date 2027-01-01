module

import Bjerknes.Physics.ConvectionColumn
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the water that convection moves in a column

Two layers of mass 1 and a step of 1, with made-up numbers.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.ConvectionColumn

/-- A draught carries water from the lower layer to the upper one, and 1/2 of it leaves the vapour there. -/
def moist : ConvectionColumn ℚ where
  mass _ := 1
  flux k := if k = 1 then 1 else 0
  carried k := if k = 1 then 2 else 0
  loss k := if k = 0 then 1 / 2 else 0
  old k := if k = 0 then 1 / 2 else 3

/-- The column meets all conditions of the theorems. -/
example : moist.new 1 0 = 1 ∧ moist.new 1 1 = 2 := by
  norm_num [ConvectionColumn.new, ConvectionColumn.rhs, ConvectionColumn.diag, moist]
example : ∑ k ∈ range 2, moist.mass k * (moist.new 1 k - moist.old k) = -(1 * ∑ k ∈ range 2, moist.loss k) := by
  refine ConvectionColumn.column_new (fun k _ => by norm_num [moist]) (fun k hk => ?_) (by norm_num [moist])
    (by norm_num [moist]) (by norm_num [moist])
  have := mem_range.1 (mem_range.2 hk)
  interval_cases k <;> norm_num [ConvectionColumn.diag, moist]
/-- Of the 1/2 that leaves the vapour, 1/4 goes to the cloud and 1/4 falls on the ground. -/
example : ∑ k ∈ range 2, moist.mass k * (moist.new 1 k - moist.old k) = -(1 * (1 / 4 + 1 / 4)) := by
  rw [ConvectionColumn.column_precip (given := fun k => if k = 0 then 1 / 4 else 0)
    (rain := fun k => if k = 0 then 0 else 1 / 4) (fun k _ => by norm_num [moist]) (fun k hk => ?_)
    (by norm_num [moist]) (by norm_num [moist]) (by norm_num [moist]) (by norm_num) (fun k hk => ?_)]
  · norm_num [sum_range_succ]
  all_goals interval_cases k <;> norm_num [ConvectionColumn.diag, moist]
example {k : ℕ} (hk : k < 2) : 0 ≤ moist.new 1 k := by
  refine ConvectionColumn.new_nonneg (n := 2) zero_le_one (fun k _ => by norm_num [moist]) (fun k _ => ?_)
    (fun k hk => ?_) hk
  · simp only [moist]; split <;> norm_num
  · interval_cases k <;> norm_num [ConvectionColumn.rhs, moist]

/-- The net mass flux is downward between the layers. -/
def downward : ConvectionColumn ℚ where
  mass _ := 1
  flux k := if k = 1 then -1 / 2 else 0
  carried _ := 0
  loss _ := 0
  old k := if k = 0 then 1 else 0

/-- **With a downward net mass flux the humidity can become negative**, though no right-hand side is. -/
example : downward.rhs 1 0 = 1 ∧ downward.rhs 1 1 = 0 ∧ downward.new 1 0 = 2 ∧ downward.new 1 1 = -1 := by
  norm_num [ConvectionColumn.new, ConvectionColumn.rhs, ConvectionColumn.diag, downward]

end BjerknesTest.ConvectionColumn

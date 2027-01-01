module

import Bjerknes.Physics.HumidityBorrowing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the repair of negative humidity
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.HumidityBorrowing

/-- Three layers of equal mass. The middle one has less than nothing. -/
def middle : ℕ → ℝ
  | 0 => 5
  | 1 => -1
  | _ => 4

/-- **The layer below pays**, and the column keeps its water. With minimum 1 the bottom layer goes from 4 to 2. -/
example : (List.range 3).map (fun k => middle k + repaired 1 1 middle 1 0 k) = [5, 1, 2] := by
  norm_num [List.range_succ, repaired, raise, lowered, middle]

/-- The same with the bottom layer short. -/
def bottom : ℕ → ℝ
  | 0 => 5
  | 1 => 4
  | _ => -1

/-- **Water is created although the layers above have plenty**: the total grows from 8 to 10. -/
example : (List.range 3).map (fun k => bottom k + repaired 1 1 bottom 1 0 k) = [5, 4, 1]
    ∧ need 1 1 bottom 1 0 2 = 2 := by
  norm_num [List.range_succ, need, repaired, raise, lowered, bottom]

/-- The hypotheses of `repaired_total_eq_iff` can be met, and both sides hold for the first column. -/
example : ∀ j ≤ 2, ∑ k ∈ Ico j 3, shortage 1 1 middle 1 0 k ≤ 0 :=
  (repaired_total_eq_iff one_pos (fun _ => one_pos) 2).1 <| by
    norm_num [sum_range_succ, repaired, raise, lowered, middle]

/-- The repair itself meets the hypotheses of `need_le`, and reaches the bound. -/
example : need 1 1 bottom 1 0 2 ≤ ∑ i ∈ range 3, (1 : ℕ → ℝ) i * (bottom i + 1 * repaired 1 1 bottom 1 0 i
    - (bottom i + 1 * (0 : ℕ → ℝ) i)) :=
  need_le one_pos (fun _ => one_pos) (fun k _ => repaired_ge one_pos k) fun k hk => by
    interval_cases k <;> norm_num [sum_range_succ, repaired, raise, lowered, bottom]

end BjerknesTest.HumidityBorrowing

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

/-- The repair itself meets the hypotheses of `need_le`. -/
example : need 1 1 bottom 1 0 2 ≤ ∑ i ∈ range 3, (1 : ℕ → ℝ) i * (bottom i + 1 * repaired 1 1 bottom 1 0 i
    - (bottom i + 1 * (0 : ℕ → ℝ) i)) :=
  need_le one_pos (fun _ => one_pos) (fun k _ => repaired_ge one_pos k) fun k _ =>
    repaired_up one_pos (fun _ => one_pos) k

/-- A column in which no layer is short stays as it is. -/
example : repaired 1 1 (fun _ => 2) 1 0 3 = (0 : ℝ) := repaired_eq_self (fun _ => by norm_num) 3

/-- Humidity, layer masses and tendencies that all differ, for a time step of 2. -/
def q : ℕ → ℝ
  | 0 => -3
  | 1 => 1
  | _ => 2

@[inherit_doc q] def dp : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | _ => 4

@[inherit_doc q] def e : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | _ => 1

/-- The first layer takes 2 from the second, which takes 6 from the third. These are masses; the flux is per unit of
time and positive downwards. -/
example : (List.range 3).map (fun k => q k + 2 * repaired 1 2 q dp e k) = [1, 1, 5 / 2]
    ∧ (List.range 3).map (repairFlux 1 1 2 q dp e) = [-1, -3, 0] := by
  norm_num [List.range_succ, repairFlux, repaired, raise, lowered, q, dp, e]

end BjerknesTest.HumidityBorrowing

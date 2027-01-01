module

import Bjerknes.Physics.CloudCover
import Mathlib.Tactic.NormNum

/-!
# Examples for the cloud cover that convection changes

The amounts are made up, so that the numbers are exact.
-/

open Bjerknes.Physics

namespace BjerknesTest.CloudCover

/-- The cut at 1, and the cut of a small cover to 0. -/
example : newCover (1 / 100) 1 2 1 = 1 ∧ newCover (1 / 100) (1 / 100) 0 1 = 0 := by norm_num [newCover]

example : 0 ≤ newCover (1 / 100) (1 / 2) (-1) 1 ∧ newCover (1 / 100) (1 / 2) (-1) 1 ≤ 1 := newCover_mem (by norm_num)

/-- No air enters the updraught: 1/2 sinks in, 1/2 leaves the updraught, 1 sinks out. -/
example : cover (1 / 2) (1 / 2) (1 / 2) 1 1 = 3 / 4 := by norm_num [cover]
example : cover (1 / 2) (1 / 2) (1 / 2) 1 1 ≤ 1 :=
  cover_le_one (by norm_num) le_rfl (by norm_num) zero_le_one (by norm_num)

/-- **With 1 that enters the updraught, the cover would be 3/2 without the cut.** -/
example : cover 1 1 1 1 1 = 3 / 2 := by norm_num [cover]
example : cover 1 1 1 1 1 ≤ 1 + 1 / (1 + 1) :=
  cover_le le_rfl le_rfl zero_le_one zero_le_one (by norm_num)

/-- Water per kg of cloudy air of 1, 3 and 2 gives a value between 1 and 3. -/
example : 1 * cover (1 / 2) (1 / 2) (1 / 2) 1 1 ≤ cover (1 / 2) (3 / 2) (1 / 2) 2 1 ∧
    cover (1 / 2) (3 / 2) (1 / 2) 2 1 ≤ 3 * cover (1 / 2) (1 / 2) (1 / 2) 1 1 :=
  inCloud_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BjerknesTest.CloudCover

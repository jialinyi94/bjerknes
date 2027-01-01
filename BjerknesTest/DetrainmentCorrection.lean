module

import Bjerknes.Physics.DetrainmentCorrection
import Mathlib.Tactic.NormNum

/-!
# Examples for the correction of detrained cloud water

The numbers are made up. The layer has no vapour, the fluxes bring 1, and the updraught hands over 3: 1 liquid and 2
ice.
-/

open Bjerknes.Physics

namespace BjerknesTest.DetrainmentCorrection

/-- 2 are missing. -/
example : humidityEstimate (0 : ℚ) 1 1 3 = -2 ∧ missing (0 : ℚ) 1 1 3 = 2 := by
  norm_num [humidityEstimate, missing]

/-- After the present correction 4 are missing. -/
example : humidityEstimate (0 : ℚ) 1 1 (3 + missing 0 1 1 3) = -4 := by
  norm_num [humidityEstimate, missing]

example : humidityEstimate (0 : ℚ) 1 1 (3 + missing 0 1 1 3) < humidityEstimate 0 1 1 3 :=
  humidityEstimate_present one_pos (by norm_num) (by norm_num [humidityEstimate])

/-- The vapour pays 5, and the cloud receives 21 / 5. -/
example : (3 + 2 : ℚ) - (presentPart 3 2 1 + presentPart 3 2 2) = 2 ^ 2 / (3 + 2) :=
  present_lost (by norm_num) (by norm_num)

/-- If all is missing, half of it is lost: the bound is reached. -/
example : (3 : ℚ) ^ 2 / (3 + 3) = 3 / 2 := by norm_num

example : (3 : ℚ) ^ 2 / (3 + 3) ≤ 3 / 2 := present_lost_le (by norm_num) (by norm_num) le_rfl

/-- With the proposed correction the vapour pays 1, the cloud receives 1, and nothing is missing. -/
example : proposedPart (3 : ℚ) 2 1 + proposedPart 3 2 2 = 3 - 2 :=
  proposed_add (by norm_num) (by norm_num)

example : humidityEstimate (0 : ℚ) 1 1 (3 - missing 0 1 1 3) = 0 := by
  rw [humidityEstimate_proposed one_pos]; norm_num [humidityEstimate]

/-- If the fluxes take 1 away instead, the estimate stays negative even without detrainment. -/
example : humidityEstimate (0 : ℚ) (-1) 1 (3 - missing 0 (-1) 1 3) = -1 := by
  rw [humidityEstimate_proposed one_pos]; norm_num [humidityEstimate]

end BjerknesTest.DetrainmentCorrection

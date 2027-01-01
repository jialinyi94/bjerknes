module

import Bjerknes.Physics.ConvectivePrecipitation
import Mathlib.Tactic.NormNum

/-!
# Examples for rain and snow that fall from convection

The numbers are made up.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.ConvectivePrecipitation

/-- Precipitation of 4 grows by 4, half of it liquid, and 1 melts. The updraught hands over 1 of each. -/
example : inCloud (1 / 2 : ℚ) 2 4 1 (1, 3) = (3, 3) := by
  norm_num [inCloud, handed, settle]

/-- The downdraught would take up 6, but only 4 falls. Nothing is left and nothing is handed over. -/
example : inCloud (1 / 2 : ℚ) 2 (-6) 0 (1, 3) = (0, 0) := by
  norm_num [inCloud, handed, settle]

/-- It takes up more rain than there is. Snow makes up for it. -/
example : inCloud (1 : ℚ) 2 (-2) 0 (1, 3) = (0, 2) := by
  norm_num [inCloud, handed, settle]

/-- Two layers in the cloud and one below. Of the 6 that form, 2 are handed over, 3 evaporate below the cloud, and 1
reaches the ground. -/
def example₁ : ℕ → ℚ × ℚ :=
  convectivePrecipitation 2 (fun k => inCloud 1 1 (2 * (k + 1)) 0) (fun _ => belowCloud 0 1 2 4 (-1) 0)

example : example₁ 3 = (1, 0) := by
  norm_num [example₁, convectivePrecipitation, inCloud, handed, settle, belowCloud, rainLoss]

/-- It meets the hypotheses of the bound. -/
example : (example₁ 3).1 + (example₁ 3).2 +
    ∑ j ∈ range 2, ((handed (1 : ℚ) 1 (2 * (j + 1)) 0).1 + (handed (1 : ℚ) 1 (2 * (j + 1)) 0).2) ≤
      ∑ j ∈ range 2, max (2 * ((j : ℚ) + 1)) 0 :=
  convectivePrecipitation_le (K := ℚ) (n := 2) (A := fun _ => 1) (D := fun _ => 1) (U := fun k => 2 * (k + 1))
    (M := fun _ => 0) (A' := fun _ => 1) (E := fun _ => 2) (B := fun _ => 4) (V := fun _ => -1) (M' := fun _ => 0)
    le_rfl (fun _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num)

/-- At 2 °C, with a step of half the melting time, melting alone stops at 0 °C. -/
example : 0 ≤ (2 : ℚ) - 1 * snowMelt (1 / 2) 100 2 / 1 :=
  snowMelt_stops (h := 1 / 2) one_pos zero_le_one (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- **With a step as long as the melting time it does not**, if enough snow falls. -/
example : (2 : ℚ) - 1 * snowMelt 1 100 2 / 1 = -2 := by
  norm_num [snowMelt]

/-- Rain on a third of the area brings the air to the humidity at which evaporation stops, here 1. -/
example : (0 : ℚ) + 1 * rainLoss 10 (1 / 3 * max 0 (1 * 1 - 0) * (3 / 1)) 10 = 1 := by
  norm_num [rainLoss]
example : (0 : ℚ) + 1 * rainLoss 10 (1 / 3 * max 0 (1 * 1 - 0) * (3 / 1)) 10 ≤ max 0 (1 * 1) :=
  rainLoss_subsaturated one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **On 45 % of the area, the value for saturated air, the limit allows more.** -/
example : (0 : ℚ) + 1 * rainLoss 10 (9 / 20 * max 0 (1 * 1 - 0) * (3 / 1)) 10 = 27 / 20 := by
  norm_num [rainLoss]

end BjerknesTest.ConvectivePrecipitation

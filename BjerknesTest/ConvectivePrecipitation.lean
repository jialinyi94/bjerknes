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
    le_rfl (fun _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by norm_num)

/-- At 2 °C, with a step of half the melting time, melting alone stops at 0 °C. -/
example : 0 ≤ (2 : ℚ) - 1 * snowMelt (1 / 2) 100 2 / 1 :=
  snowMelt_stops (h := 1 / 2) one_pos zero_le_one (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- **With a step as long as the melting time it does not**, if enough snow falls. -/
example : (2 : ℚ) - 1 * snowMelt 1 100 2 / 1 = -2 := by
  norm_num [snowMelt]

/-- Rain on a sixth of the area brings the air to 1/2, and the humidity at saturation from 1 down to that. -/
example : rainLoss 10 (1 / 6 * max 0 (1 * 1 - 0) * (3 / 1)) 10 = (1 / 2 : ℚ) := by
  norm_num [rainLoss]
example : let x := (1 : ℚ) * rainLoss 10 (1 / 6 * max 0 (1 * 1 - 0) * (3 / 1)) 10
    0 + x ≤ max 0 (1 * (1 - 1 * x)) :=
  rainLoss_subsaturated one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **On a third of the area it brings the air to 1, while saturation falls to 0.** -/
example : rainLoss 10 (1 / 3 * max 0 (1 * 1 - 0) * (3 / 1)) 10 = (1 : ℚ) := by
  norm_num [rainLoss]

/-- At 20 °C and 900 hPa, 4 g/kg below saturation, the approximate wet-bulb temperature is 2.5 K lower. -/
example : |wetBulb (293.16 : ℚ) 90000 0.016 0.012 - 290.64| < 0.01 := by
  norm_num [wetBulb, abs_lt]

example : wetBulb (293.16 : ℚ) 90000 0.016 0.012 ≤ 293.16 :=
  wetBulb_le (by norm_num)

/-- **At 40 °C and 900 hPa the formula gives more than the temperature.** -/
example : (313.16 : ℚ) < wetBulb 313.16 90000 0.053 0.012 := by
  norm_num [wetBulb]

/-- Saturated air at the base and the top of a shallow cloud: it rains in 45 % of the area, the largest value. -/
example : rainArea false (0.05 : ℚ) 0.6 1 = 9 * 0.05 := by
  norm_num [rainArea]

example : rainArea false (0.05 : ℚ) 0.6 1 ≤ 9 * 0.05 :=
  rainArea_le (by norm_num) (by norm_num) le_rfl

example : 0 ≤ evaporationRate 9.80665 0.05 0.016 0.012 90000 100000 1e-4 2000 :=
  evaporationRate_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BjerknesTest.ConvectivePrecipitation

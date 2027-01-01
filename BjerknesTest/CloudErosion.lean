module

import Bjerknes.Physics.CloudErosion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the erosion of cloud edges

The humidity at saturation is 10 g per kg, the mean humidity 8 g per kg, the cloud cover 1/2, and the cloud holds 1/10 g
per kg of air. `k` = 2 is that of warm air.
-/

open Bjerknes.Physics

namespace BjerknesTest.CloudErosion

example : mixed (1 / 10 ^ 14) (1 / 2) 10 8 = (2 : ℚ) := by
  rw [mixed_eq (by norm_num) (by norm_num)]
  norm_num

/-- The air outside the cloud then has 6 g per kg. -/
example : environment (1 / 10 ^ 14) (1 / 2) 10 8 = (6 : ℚ) := by norm_num [environment]

/-- **With a cloud cover of 9/10 the humidity outside the cloud would be -10 g per kg.** -/
example : environment (1 / 10 ^ 14) (9 / 10) 10 8 = (-10 : ℚ) := by norm_num [environment]

example : environment (1 / 10 ^ 14) (9 / 10) 10 8 < (0 : ℚ) :=
  (environment_neg_iff (by norm_num)).2 (by norm_num)

/-- With a rate of 1/100 per step, a tenth of the cloud evaporates and 1/20 of its cover goes. -/
example : erosion (1 / 10 ^ 14) (1 / 2) (1 / 100) 2 10 8 (1 / 10) = (1 / 100 : ℚ) := by
  norm_num [erosion, mixed, environment, evaporationLimit]

/-- With a rate of 2 and more water in the cloud, the limit of saturation acts. -/
example : erosion (1 / 10 ^ 14) (1 / 2) 2 2 10 8 3 = evaporationLimit 2 10 (8 : ℚ) := by
  norm_num [erosion, mixed, environment, evaporationLimit]

example : erosion (1 / 10 ^ 14) (1 / 2) 2 2 10 8 3 ≤ evaporationLimit 2 10 (8 : ℚ) := erosion_le_limit
example : mixed (1 / 10 ^ 14) 1 10 8 = (0 : ℚ) := mixed_overcast

example : areaAfterErosion (1 / 100) (1 / 2) (1 / 10) (1 / 100) = (19 / 40 : ℚ) := by norm_num [areaAfterErosion]

example := erosion_mem (ε := (1 / 10 ^ 14 : ℚ)) (a := 1 / 2) (b := 1 / 100) (k := 2) (s := 10) (q := 8) (w := 1 / 10)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example := area_mem_erosion (m := (1 / 100 : ℚ)) (a := 1 / 2) (w := 1 / 10) (e := 1 / 100) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
example := inCloud_le (m := (1 / 100 : ℚ)) (a := 1 / 2) (w := 1 / 10) (e := 1 / 100) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
example : areaAfterErosion (1 / 100) (1 / 2) (1 / 10) (1 / 10) = (1 / 2 / 2 : ℚ) :=
  area_dry (by norm_num) (by norm_num) (by norm_num)

/-- Cover below 1/100: more than half of it can go, here all of it and more. The program then sets it to 0. -/
example : areaAfterErosion (1 / 100) (1 / 250) (1 / 10) (1 / 10) = (-1 / 1000 : ℚ) := by norm_num [areaAfterErosion]

/-- One amount at its limit brings the layer to saturation, which is lower after the cooling. -/
example : 8 + evaporationLimit 2 10 8 = (10 - (2 - 1) * evaporationLimit 2 10 8 : ℚ) := by norm_num [evaporationLimit]

/-- **Three amounts at their limit**: the layer is above saturation by twice what it was below. Made up. -/
example : 8 + ∑ _i : Fin 3, evaporationLimit 2 10 8 - (10 - (2 - 1) * ∑ _i : Fin 3, evaporationLimit 2 10 8)
    = (2 * (10 - 8) : ℚ) := by
  rw [together_eq (by norm_num) (by norm_num) fun _ _ => rfl]
  norm_num

example := together_le (t := Finset.univ) (f := ![1 / 2, 1, 1 / 4]) (k := (2 : ℚ)) (s := 10) (q := 8) (by norm_num)
  (by norm_num) fun i _ => by fin_cases i <;> norm_num [evaporationLimit]

end BjerknesTest.CloudErosion

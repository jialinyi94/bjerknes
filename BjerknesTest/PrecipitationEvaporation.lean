module

import Bjerknes.Physics.PrecipitationEvaporation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Examples for the cover and the evaporation of precipitation
-/

open Bjerknes.Physics

namespace BjerknesTest.PrecipitationEvaporation

/-- Precipitation over 1/2 of the area, below a cloud cover of 2/5, meets a cloud cover of 3/5. -/
example : (3 / 5 : ℚ) ≤ overlap (1 / 10 ^ 6) (1 / 2) (2 / 5) (3 / 5) :=
  (le_max_left _ _).trans (cloud_le_overlap (by norm_num) (by norm_num) (by norm_num) (by norm_num))

example : overlap (1 / 10 ^ 6) (1 / 2) (2 / 5) (3 / 5) = (2 / 3 : ℚ) := by norm_num [overlap]
example := overlap_mem (δ := (1 / 10 ^ 6 : ℚ)) (c := 1 / 2) (a' := 2 / 5) (a := 3 / 5) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
example : overlap (1 / 10 ^ 6) (2 / 5) (2 / 5) (3 / 5) = max (3 / 5) (2 / 5 : ℚ) :=
  overlap_max (by norm_num) (by norm_num)
example := cloud_le_shrunk (c := (2 / 3 : ℚ)) (a := 3 / 5) (f := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
example := le_overlap (δ := (1 / 10 ^ 6 : ℚ)) (c := 1 / 2) (a' := 2 / 5) (a := 3 / 5) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
example := overlap_random (δ := (1 / 10 ^ 6 : ℚ)) (c := 1 / 2) (a := 3 / 5) (by norm_num) (by norm_num)
example := evaporation_le (c := (1 / 2 : ℚ)) (b := 100) (k := 2) (s := 4 / 5) (q := 1 / 2) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

/-- Precipitation that begins inside a cloud of cover 9/20: with the minimum it covers 1/10. -/
example : max (1 / 10) (overlap (1 / 10 ^ 6) 0 (9 / 20) (9 / 20)) = (1 / 10 : ℚ) := by
  rw [overlap_start (by norm_num) (by norm_num) le_rfl]
  norm_num

/-- Humidity 1/2, where it is 1 at saturation over liquid water and 9/10 over ice, and cooling as large as at high
temperatures. Rain that covers everything evaporates at a high rate up to a relative humidity of 4/5. -/
example : (1 / 2 : ℚ) + evaporation 1 100 2 (4 / 5 * 1) (1 / 2)
    ≤ 4 / 5 * (1 - (2 - 1) * evaporation 1 100 2 (4 / 5 * 1) (1 / 2)) :=
  rain_subsaturated (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [evaporation]) le_rfl

/-- The same with snow, where there is no cloud. -/
example : (1 / 2 : ℚ) + evaporation 1 100 2 (9 / 10) (outside (1 / 10 ^ 14) 0 (9 / 10) (1 / 2))
    ≤ 9 / 10 - (2 - 1) * evaporation 1 100 2 (9 / 10) (outside (1 / 10 ^ 14) 0 (9 / 10) (1 / 2)) :=
  snow_subsaturated (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl

/-- **Rain and snow together go beyond saturation**, over ice and over liquid water, with the numbers above. These are
made up: the rate is high. -/
example : let e : ℚ := evaporation 1 100 2 (4 / 5 * 1) (1 / 2)
      + evaporation 1 100 2 (9 / 10) (outside (1 / 10 ^ 14) 0 (9 / 10) (1 / 2))
    9 / 10 - (2 - 1) * e < 1 / 2 + e ∧ 1 - (2 - 1) * e < 1 / 2 + e := by
  norm_num [evaporation, outside, environment]

end BjerknesTest.PrecipitationEvaporation

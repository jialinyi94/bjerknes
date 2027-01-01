module

import Bjerknes.Physics.MeltingFreezing
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Examples for melting and freezing

3/1000 is about the amount, in kg per kg of air, whose melting cools the air by 1 K.
-/

open Bjerknes.Physics

namespace BjerknesTest.MeltingFreezing

/-- 1 g of ice and 3 g of snow, of which 2 g may melt. -/
example : share (1 / 1000) (1 / 1000 + 3 / 1000) (2 / 1000) + share (3 / 1000) (1 / 1000 + 3 / 1000) (2 / 1000)
    = (2 / 1000 : ℚ) := by
  rw [share_add (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : share (1 / 1000) (4 / 1000) (2 / 1000) = (1 / 2000 : ℚ) := by norm_num [share]
example := share_mem (q := (1 / 1000 : ℚ)) (Q := 4 / 1000) (M := 2 / 1000) (by norm_num) (by norm_num) (by norm_num)

/-- A time step of 900 s, air at 5 °C with a wet bulb at 3 °C, and 20 g of ice and snow: some melts, and the air stays
above 0 °C. -/
example : (0 : ℚ) ≤ 5 - min (20 / 1000) (phaseLimit (1 / 8) (3 / 1000) 3) / (3 / 1000) :=
  stops_at_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (0 : ℚ) < phaseLimit (1 / 8) (3 / 1000) 3 := by norm_num [phaseLimit]

/-- **A time step of 3600 s, saturated air at 3 °C and 12 g of ice and snow: melting alone cools the air to -0.75 °C.**
The check for supersaturation at the end of the scheme then warms it again. -/
example : (3 : ℚ) - min (12 / 1000) (phaseLimit (1 / 2) (3 / 1000) 3) / (3 / 1000) = -3 / 4 := by
  norm_num [phaseLimit]

example : ¬ ∀ Q : ℚ, 0 ≤ Q → 0 ≤ 3 - min Q (phaseLimit (1 / 2) (3 / 1000) 3) / (3 / 1000) := by
  rw [stops_at_zero_iff_of_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With the same step and wet bulb, drier air at 5 °C stays above 0 °C, although `h * (1 + x / 2)` is more than 1. -/
example : ∀ Q : ℚ, 0 ≤ Q → 0 ≤ 5 - min Q (phaseLimit (1 / 2) (3 / 1000) 3) / (3 / 1000) := by
  rw [stops_at_zero_iff (by norm_num) (by norm_num)]
  norm_num

/-- 2 K below the threshold and with 10 g of liquid, the air warms by exactly 2 K. -/
example : min (10 / 1000) (homogeneousLimit (3 / 1000) 2) / (3 / 1000) = (2 : ℚ) := by norm_num [homogeneousLimit]

example : min (10 / 1000) (homogeneousLimit (3 / 1000) 2) / (3 / 1000) ≤ max (2 : ℚ) 0 := homogeneous_le (by norm_num)

end BjerknesTest.MeltingFreezing

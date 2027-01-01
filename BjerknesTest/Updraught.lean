module

import Bjerknes.Physics.ConvectiveRain
import Bjerknes.Physics.Updraught
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Examples for the updraught and its precipitation

The numbers are made up. The mass flux at the lower level is 10 and the limit 11.
-/

open Bjerknes.Physics

namespace BjerknesTest.Updraught

/-- 4 enters and 1 leaves, which would be 2 too much. So only 2 enters. -/
example : entering (11 : ℚ) 10 4 1 = 2 ∧ leaving (11 : ℚ) 10 4 1 = 1 ∧ upward (11 : ℚ) 10 4 1 = 11 := by
  norm_num [entering, leaving, upward, notEntering, tooMuch]

/-- With a limit of 9 the lower level has 1 too much already. Nothing of what enters can make up for this, so more
leaves. -/
example : entering (9 : ℚ) 10 4 1 = 1 ∧ leaving (9 : ℚ) 10 4 1 = 2 ∧ upward (9 : ℚ) 10 4 1 = 9 := by
  norm_num [entering, leaving, upward, notEntering, tooMuch]

example : upward (11 : ℚ) 10 4 1 = min (10 + 4 - 1) 11 := upward_eq

example : 0 ≤ entering (9 : ℚ) 10 4 1 ∧ entering (9 : ℚ) 10 4 1 ≤ 4 := entering_mem (by norm_num) (by norm_num)

/-- In air with a relative humidity of 50 %, a shallow updraught loses more than it takes up. -/
example : (10 : ℚ) + 4 - 4 * (8 / 5 - 1 / 2) < 10 := by
  rw [shallow_flux]
  norm_num

example : 0 ≤ enteringNext (0.00175 : ℚ) 200 0.8 1 10 ∧ enteringNext (0.00175 : ℚ) 200 0.8 1 10 ≤ 2 / 5 * 10 :=
  enteringNext_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- From 6, with a drag of 0.2 and the work 1.2, the kinetic energy becomes 5. -/
example : kinetic (6 : ℚ) 0.2 1.2 - 6 = 1.2 - 2 * 0.2 * ((6 + kinetic (6 : ℚ) 0.2 1.2) / 2) ∧
    kinetic (6 : ℚ) 0.2 1.2 = 5 :=
  ⟨kinetic_eq (by norm_num) (by norm_num), by norm_num [kinetic]⟩

example : 0 ≤ kinetic (6 : ℚ) 0.2 0 ∧ kinetic (6 : ℚ) 0.2 0 ≤ 6 := kinetic_mem (by norm_num) (by norm_num) (by norm_num)

example : 10 ≤ slowed 1 10 0.8 (-2) 3 := le_slowed (by norm_num)

example : Continues (5 : ℚ) 10 (-3) (-4e-3) ∧ ¬Continues (5 : ℚ) 10 (-3) 0 := by norm_num [Continues]

/-- Cloud water 1 from below, 1 that condenses, and any rate. -/
example : 0 ≤ remaining 1 1 2 1 ∧ remaining 1 1 2 1 ≤ 1 + 1 := remaining_mem (by norm_num) (by norm_num) (by norm_num)

example (s : ℝ) : HasDerivAt (remaining 1 1 2) (1 - 2 * remaining 1 1 2 s) s := remaining_deriv (by norm_num) s

example : cloudWater 5 1 1 2 = remaining 1 1 2 1 :=
  cloudWater_eq (by norm_num) (by norm_num) (by norm_num)
    ((remaining_mem (by norm_num) (by norm_num) (by norm_num)).2.trans (by norm_num))

example : cloudWater 5 1 1 2 + newPrecipitation 5 1 1 2 = 1 + 1 := cloudWater_add (by norm_num) (by norm_num)

example : carried 1 1 2 = remaining 1 1 2 1 := carried_eq (by norm_num) (by norm_num) (by norm_num)

example : 0 < fallout 0.5 4 1e-3 := fallout_pos (by norm_num) (by norm_num)

example : 0 ≤ draughtFreezing 1e-3 260 262 259 1e-5 0.1 :=
  draughtFreezing_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BjerknesTest.Updraught

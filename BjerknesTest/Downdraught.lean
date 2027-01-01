module

import Bjerknes.Physics.Downdraught
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the start and the descent of the downdraught

The numbers are made up. The mass flux at the upper level is 10, and a part of 0.1 enters and leaves.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.Downdraught

/-- Negative buoyancy adds a part of 0.1: 2 enter and 1 leaves. -/
example : entrained (0.3 : ℚ) 0.1 0.1 100 10 = 2 ∧ below (0.3 : ℚ) 0.1 0.1 100 10 = 11 := by
  norm_num [below, entrained]

/-- With strong buoyancy at most 30 % enters. -/
example : entrained (0.3 : ℚ) 0.1 5 100 10 = 3 := by norm_num [entrained]

/-- A weak updraught: nothing enters, and the downdraught stays stronger than 75 % of the updraught, here 4. -/
example : entrained (0.3 : ℚ) 0.1 0.1 4 10 = 0 ∧ below (0.3 : ℚ) 0.1 0.1 4 10 = 9 := by
  norm_num [below, entrained]

example : below (0.3 : ℚ) 0.1 0.1 100 10 ≤ (1 + 0.3) * 10 := below_le (by norm_num) (by norm_num) (by norm_num)

example : 0 < below (0.3 : ℚ) 0.1 0.1 100 10 := below_pos (by norm_num) (by norm_num)

/-- The lowest part begins at the pressure 90 and the ground is at 100. At the pressure 98 a fifth is left. -/
example : (10 : ℚ) - ∑ j ∈ range 2, 10 * ((90 + 4 * ((j + 1 : ℕ) : ℚ)) - (90 + 4 * (j : ℚ))) /
    (100 - (90 + 4 * ((0 : ℕ) : ℚ))) = 10 * (1 / 5) :=
  (nearGround_eq (m := 10) (p := fun k => 90 + 4 * (k : ℚ)) (ps := 100) (by norm_num) 2).trans (by norm_num)

/-- Of 11 parts, 2 are new and have the humidity 8 instead of 5. -/
example : blended (10 : ℚ) 2 1 5 8 = 5 + 2 / 11 * 3 := by norm_num [blended]

example : min 5 8 ≤ blended (10 : ℚ) 2 1 5 8 ∧ blended (10 : ℚ) 2 1 5 8 ≤ max 5 8 :=
  blended_mem (by norm_num) (by norm_num) (by norm_num)

/-- 11 units of mass evaporate 0.1 each. With the precipitation 2 the downdraught goes on, with 1 it ends. -/
example : surviving (-1 : ℚ) 2 0.1 11 = 11 ∧ surviving (-1 : ℚ) 1 0.1 11 = 0 := by norm_num [surviving]

example : (0 : ℚ) < 2 - surviving (-1) 2 0.1 11 * 0.1 := rain_pos (by norm_num)

/-- With the mass flux 3 and 0.1 to take up, the precipitation must be more than 3. -/
example : Starts (-1 : ℚ) 4 3 0.1 ∧ ¬Starts (-1 : ℚ) 3 3 0.1 ∧ rainAfterStart (4 : ℚ) 3 0.1 = 3.85 := by
  norm_num [Starts, rainAfterStart]

example : 19 / 20 * 4 < rainAfterStart (4 : ℚ) 3 0.1 := rainAfterStart_gt (b := -1) (by norm_num [Starts])

example : rainAfterStart (4 : ℚ) 3 0.1 ≤ 4 := rainAfterStart_le (by norm_num) (by norm_num)

/-- Cloud air of 300 K and saturated air of 296 K are together lighter than air of 297 K, and heavier than air of
299 K. -/
example : 0 < startBuoyancy (0 : ℚ) 300 0 296 0 297 0 ∧ startBuoyancy (0 : ℚ) 300 0 296 0 299 0 < 0 := by
  norm_num [startBuoyancy, startMix]

/-- A mass flux of 10 at the cloud base gives 3, downward. -/
example : startFlux (0.3 : ℚ) 10 1 = -3 := by norm_num [startFlux]

/-- Of eight levels, the energy `(k - 4) ^ 2` is smallest at level 4. -/
example : IsLowest 8 (fun k => ((k : ℚ) - 4) ^ 2) 4 := by
  refine ⟨by norm_num, fun j _ h => ?_⟩
  have : j ≤ 6 := by omega
  interval_cases j <;> norm_num

/-- The mixture is heavier from level 5 on, so the downdraught starts there. -/
example : StartsAt 8 4 2 7 (fun k => 4.5 - (k : ℚ)) (fun _ => 0.1) 4 3 5 := by
  refine ⟨by norm_num [Starts], fun j hj h => ?_⟩
  have l : j < 5 := hj
  have g : 4 ≤ j := h.2.1
  obtain rfl : j = 4 := by omega
  norm_num [Starts] at h

end BjerknesTest.Downdraught

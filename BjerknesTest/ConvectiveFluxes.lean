module

import Bjerknes.Physics.ConvectiveFluxes
import Mathlib.Tactic.NormNum

/-!
# Examples for the final fluxes of the draughts

The numbers are made up.
-/

open Bjerknes.Physics

namespace BjerknesTest.ConvectiveFluxes

/-- From the cloud base at 900 to the ground at 1000: half the flux at 950, and a quarter for mid-level convection. -/
example : toGround 1 (1000 : ℚ) 900 950 = 1 / 2 ∧ toGround 2 (1000 : ℚ) 900 950 = 1 / 4 := by
  norm_num [toGround]

/-- In two steps, as in the program. -/
example : toGround 2 (1000 : ℚ) 900 920 * toGround 2 1000 920 950 = toGround 2 1000 900 950 :=
  toGround_mul (by norm_num)

example : 0 ≤ toGround 2 (1000 : ℚ) 900 950 ∧ toGround 2 (1000 : ℚ) 900 950 ≤ 1 :=
  toGround_mem (by norm_num) (by norm_num) (by norm_num)

/-- A downdraught that is stronger than the updraught at one of three levels. -/
def up : ℕ → ℚ := fun _ => 1
def down : ℕ → ℚ := fun k => if k = 1 then -2 else -1 / 2

/-- It is halved and a little more, at all levels. -/
example : downScale (49 / 50) 0 up down 3 = 49 / 100 := by
  norm_num [downScale, up, down]

theorem down_nonpos (k : ℕ) : down k ≤ 0 := by
  unfold down; split_ifs <;> norm_num

/-- The bound at the level where it was too strong is reached. -/
example : (1 - 49 / 50) * up 1 - 0 ≤ up 1 + downScale (49 / 50) 0 up down 3 * down 1 :=
  net_nonneg (by norm_num) le_rfl (fun _ => zero_le_one) down_nonpos (by norm_num)

example : up 1 + downScale (49 / 50) 0 up down 3 * down 1 = 1 / 50 := by
  norm_num [downScale, up, down]

end BjerknesTest.ConvectiveFluxes

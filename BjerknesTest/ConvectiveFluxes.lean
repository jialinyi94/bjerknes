module

import Bjerknes.Physics.ConvectiveFluxes
import Bjerknes.Physics.Downdraught
import Mathlib.Tactic.Linarith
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

/-- The bound at the level where it was too strong is reached. -/
example : (1 - 49 / 50) * up 1 - 0 ≤ up 1 + downScale (49 / 50) 0 up down 3 * down 1 :=
  net_ge (by norm_num) le_rfl zero_le_one (by norm_num)

example : 0 ≤ up 1 + downScale (49 / 50) 0 up down 3 * down 1 :=
  net_nonneg (by norm_num) le_rfl zero_le_one (by norm_num) (by norm_num [up])

example : up 1 + downScale (49 / 50) 0 up down 3 * down 1 = 1 / 50 := by
  norm_num [downScale, up, down]

/-- **Without an updraught, a downdraught weaker than the tolerance stays**, and the net mass flux is downward. -/
example : (0 : ℚ) + downScale 0.98 1e-15 (fun _ => 0) (fun _ => -5e-16) 1 * (-5e-16) < 0 := by
  norm_num [downScale]

/-- The downdraught that `CUDDRAFN` computes meets the condition of `newStart_le`, also after a common factor of 1/2. -/
example : newStart (1 : ℚ) 2 (1 / 2 * (1 / 10)) (1 / 2 * below 0.3 (1 / 50) (1 / 10) 1 (1 / 10)) ≤ 1 / 2 * (1 / 10) :=
  newStart_le (by norm_num) <| by
    have := below_le (c := (0.3 : ℚ)) (e := 1 / 50) (o := 1 / 10) (u := 1) (m := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    linarith

end BjerknesTest.ConvectiveFluxes

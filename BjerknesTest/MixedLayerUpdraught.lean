module

import Bjerknes.Physics.MixedLayerUpdraught
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Examples for the updraughts of the mixed layer
-/

open Bjerknes.Physics

namespace BjerknesTest.MixedLayerUpdraught

/-- Warm dry ground and cold wet ground: the vapour makes the air light enough to rise. -/
example : buoyancyFlux (6 / 10 : ℚ) 300 (1 / 100) (-1 / 10000) < 0 := by norm_num [buoyancyFlux]

/-- Five layers. The parcel rises in the lowest three. -/
def rises (k : ℕ) : Bool := 3 ≤ k

example : highestLayer rises 5 = 3 := by decide

example : highestLayer (fun _ => false) 5 = 5 := by decide

example : rises 2 = false := not_of_lt_highestLayer (L := 5) le_rfl (by decide) (by decide)

example : 0 ≤ baseFlux 0.4 9.8 10 1000 300 (-0.2) 1.2 :=
  baseFlux_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : baseFlux 0.4 9.8 10 1000 300 0.1 1.2 = 0 := baseFlux_eq_zero (by norm_num)

/-- A layer of 900 m. At a third of it the bound is reached. -/
example : liftAt 1 10 900 100 300 = 40 / 3 ∧ 4 / 27 * (1 * 900 / 10 : ℝ) = 40 / 3 := by
  norm_num [liftAt]

example : liftAt 1 10 900 100 600 ≤ 4 / 27 * (1 * 900 / 10) := liftAt_le (by norm_num) (by norm_num) (by norm_num)

/-- The limit acts. -/
example : liftAt 1 10 900 5 300 = 5 := by norm_num [liftAt]

example : 0 ≤ liftAt 1 10 900 5 300 ∧ liftAt 1 10 900 5 300 ≤ 5 :=
  liftAt_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- With much exchange the wind goes beyond the one around, which is 0, but not further away than before. -/
example : windAbove (3 : ℚ) 8 0 = -4 ∧ |windAbove (3 : ℚ) 8 0 - 0| ≤ |8 - 0| :=
  ⟨by norm_num [windAbove], abs_windAbove_sub_le (by norm_num) _ _⟩

example : 0 ≤ windExchange 1e-10 2 1 := windExchange_nonneg _ _ _

end BjerknesTest.MixedLayerUpdraught

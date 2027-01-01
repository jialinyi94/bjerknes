module

import Bjerknes.Physics.RainCollection
import Mathlib.Tactic.NormNum

/-!
# Examples for rain that snow and ice collect

All constants are 1, and the numbers are made up.
-/

open Bjerknes.Physics Real

namespace BjerknesTest.RainCollection

/-- Equal slopes: the integral has an exact value. -/
example : collected 1 1 1 1 1 1 = 15 / 2 * π ^ 2 := by
  rw [collected_eq 1 1 1 1 one_pos one_pos, programCollected]
  ring

/-- **In air of density 1/2 the formula in 48r1.1 gives a quarter of the mass per mass of air.** -/
example : programCollected (1 / 2) 1 1 1 1 1 2 = 1 / 4 * (collected 1 1 1 1 1 2 / (1 / 2)) := by
  rw [program_eq 1 1 1 1 one_pos two_pos (by norm_num)]
  norm_num

end BjerknesTest.RainCollection

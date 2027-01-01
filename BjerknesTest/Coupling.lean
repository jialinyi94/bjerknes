module

import Bjerknes.Physics.Coupling
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Examples for the coupling of physics and dynamics
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.Coupling

/-- Two processes: cooling at a fixed rate, and a pull towards 280 that sees the state after the cooling. -/
def physics : List (ℚ → ℚ) := [fun _ => -1, fun T => (280 - T) / 4]

/-- The dynamics takes the value from 284 to 286 in a time step of 2. The pull starts from 284 = 286 - 2. -/
example : rates (2 : ℚ) 284 (tendency (2 : ℚ) 286 284) physics = [-1, -1]
    ∧ stateUpdate (2 : ℚ) 284 (processes (2 : ℚ) 284 (tendency (2 : ℚ) 286 284) physics) = 282 := by
  decide +kernel

/-- Half of the slow part of 3 is replaced by half of the 5 from the step before: 10 becomes 11. -/
example : averaging (1 / 2) 2 (slowPart 10 4 3) (saveSlow 2 5 false) false = (1 : ℚ) := by decide +kernel

/-- **A process that acts only in the first step counts one and a half times.** -/
example : ∑ i ∈ range 5, slowUsed (1 / 2 : ℚ) 2 (fun n => if n = 0 then 1 else 0) i = 3 / 2 := by decide +kernel

/-- Rain that forms at the rate 1 in the steps 1 and 2 only, from vapour. -/
def rain (n : ℕ) : ℚ := if n = 1 ∨ n = 2 then 1 else 0

/-- **The total of water changes**: in step 1 half of the rain is not yet taken from the vapour. In step 3 this is made
up for. -/
example :
    (List.range 5).map (fun n => slowUsed (1 / 2) 2 (fun i => -rain i) n + rain n) = [0, 1 / 2, 0, -1 / 2, 0] := by
  decide +kernel

/-- A slow part that is 1 at the first of two points and 0 at the second. -/
def slow (j : Fin 2) : ℚ := if j = 0 then 1 else 0

/-- **In moving air averaging changes the sum over the points.** The slow part is the same in every step, and air comes
to both points from the first. The sum is 3/2 instead of 1. -/
example : ∑ j, (slow j + averaging (1 / 2) 2 (slow j) (saveSlow 2 (slow 0) false) false) = 3 / 2 := by decide +kernel

end BjerknesTest.Coupling

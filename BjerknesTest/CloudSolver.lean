module

import Bjerknes.Physics.CloudSolver
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Examples for the implicit solve of the cloud scheme
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.CloudSolver

/-- The rates of falling out, for ice, rain and snow. The order is liquid, ice, rain, snow, vapour. -/
def fall : Fin 5 → ℚ := ![0, 1 / 2, 3, 1, 0]

/-- Liquid turns into rain at the rate 1/2 and into snow at the rate 1/4, ice into snow at the rate 1/10, and convection
takes away liquid and ice at the rate 1/10. All are per unit of what is there at the end. -/
def rate : Fin 5 → Fin 5 → ℚ :=
  ![![1 / 10, 0, 0, 0, 0], ![0, 1 / 10, 0, 0, 0], ![1 / 2, 0, 0, 0, 0], ![1 / 4, 1 / 10, 0, 0, 0], 0]

/-- The right-hand side. Snow is a little below zero. -/
def known : Fin 5 → ℚ := ![1, 1, 1, -1 / 2, 5]

/-- The solution by the program's elimination. -/
def after : Fin 5 → ℚ := eliminate 5 (cloudMatrix fall rate) known

example : after = ![20 / 37, 10 / 17, 47 / 148, -385 / 2516, 5] := by decide +kernel

/-- It solves the system, and has less below zero than the right-hand side. -/
example : (∀ j, ∑ k, cloudMatrix fall rate j k * after k = known j) ∧ ∑ j, max (-after j) 0 ≤ ∑ j, max (-known j) 0 :=
  have B : ∀ j k, 0 ≤ rate j k := by decide +kernel
  have F : ∀ j, 0 ≤ fall j := by decide +kernel
  have s := eliminate_solves (cloudMatrix_off (fall := fall) B) (one_le_cloudMatrix_colSum F B) known
  ⟨s, negPart_solution_le (cloudMatrix_off B) (one_le_cloudMatrix_colSum F B) s⟩

/-- The elimination divides by these. -/
example : ∀ j, 1 ≤ pivots 5 (cloudMatrix fall rate) j := by decide +kernel

/-- **The reset opens a gap in the budget.** Snow is set to zero, so none falls out. But the solve has counted -385/2516
of it as falling out. So the sum is too large by 385/2516: without the reset it would be the total of `known`. -/
example : ∑ j, known j - (∑ j, resetSmall 0 4 after j + ∑ j, (fall j + rate j j) * resetSmall 0 4 after j)
    = -385 / 2516 := by
  decide +kernel

end BjerknesTest.CloudSolver

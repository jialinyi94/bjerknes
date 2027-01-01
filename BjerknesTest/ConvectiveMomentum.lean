module

import Bjerknes.Physics.ConvectiveMomentum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the wind that convection changes

The numbers are made up. Two layers of mass 1 have the winds 4 and 0. At the level between them the updraught carries a
mass of 1 with the wind 0 per unit of time, and the step is 1.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.ConvectiveMomentum

def wind : DraughtWind ℚ where
  mass _ := 1
  up k := if k = 1 then 1 else 0
  down _ := 0
  windUp _ := 0
  windDown _ := 0
  old k := if k = 0 then 4 else 0

/-- The upper layer slows down and the lower one speeds up. -/
example : wind.new 1 0 = 2 ∧ wind.new 1 1 = 2 := by
  norm_num [wind, DraughtWind.new, DraughtWind.column, ConvectionColumn.new, ConvectionColumn.rhs,
    ConvectionColumn.diag]

theorem diag_ne (k : ℕ) : wind.column.diag 1 k ≠ 0 := by
  simp only [wind, DraughtWind.column, ConvectionColumn.diag]
  split_ifs <;> norm_num

/-- The column keeps its momentum. -/
example : ∑ k ∈ range 2, wind.mass k * (wind.new 1 k - wind.old k) = 0 :=
  DraughtWind.momentum_column (fun _ _ => one_ne_zero) (fun k _ => diag_ne k) rfl rfl rfl rfl

example : (wind.shift 7).new 1 1 = wind.new 1 1 + 7 :=
  DraughtWind.new_shift 7 rfl rfl fun j _ => diag_ne j

/-- Everything moves with the wind 5. -/
example : ({ wind with old := fun _ => 5, windUp := fun _ => 5, windDown := fun _ => 5 } : DraughtWind ℚ).new 1 1 = 5 :=
  DraughtWind.new_uniform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl fun j _ => diag_ne j

/-! The winds change by -2 and 2. -/

def old : ℕ → ℚ := wind.old
def change : ℕ → ℚ := fun k => if k = 0 then -2 else 2
def zero : ℕ → ℚ := fun _ => 0

/-- **The column loses a kinetic energy of 4, and the program gives it a heat of 8.** -/
example : kineticEnergy 2 (fun _ => 1) old zero = 8 ∧
    kineticEnergy 2 (fun _ => 1) (fun k => old k + 1 * change k) zero = 4 ∧
    frictionTotal 2 (fun _ => 1) old zero change zero = 8 := by
  norm_num [kineticEnergy, frictionTotal, old, wind, change, zero, sum_range_succ]

/-- The layers receive this heat in equal parts. -/
example : ∑ k ∈ range 2, 1 * frictionHeat 2 (fun _ => 1) old zero change zero (fun _ => 2) k =
    frictionTotal 2 (fun _ => 1) old zero change zero :=
  sum_frictionHeat (by norm_num)

end BjerknesTest.ConvectiveMomentum

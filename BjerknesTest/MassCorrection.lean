module

import Bjerknes.Advection.Interpolation
import Bjerknes.Advection.MassCorrection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the mass correction
-/

open Bjerknes.Advection

namespace BjerknesTest.MassCorrection

/-- Six points on a circle with water at one of them. -/
noncomputable def before : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]

/-- Cubic interpolation half-way between the points, as for a uniform wind. -/
noncomputable def cubic (i : Fin 6) : ℝ :=
  weightedValue (cubicWeight (fun k : Fin 4 => ((k : ℕ) : ℝ)) (3 / 2))
    ![before (i - 1), before i, before (i + 1), before (i + 2)]

/-- The same with the limiter. -/
noncomputable def after (i : Fin 6) : ℝ := limit (before i) (before (i + 1)) (cubic i)

theorem cubic_eq : cubic = ![-1 / 16, 9 / 16, 9 / 16, -1 / 16, 0, 0] := by
  funext i
  fin_cases i <;> simp [cubic, weightedValue, cubicWeight, before, Matrix.cons_val] <;> norm_num

theorem after_eq : after = ![0, 9 / 16, 9 / 16, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [after, cubic_eq, limit, before, Matrix.cons_val] <;> norm_num

/-- **Advection does not keep the total, not even for a uniform wind on a uniform grid.** Without the limiter the total
stays 1 here, with the limiter it grows to 9/8. -/
example : total 1 before = 1 ∧ total 1 cubic = 1 ∧ total 1 after = 9 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [total, before, cubic_eq, after_eq, Fin.sum_univ_six, Matrix.cons_val] <;> norm_num

/-- The linear interpolation. -/
noncomputable def linearAfter : Fin 6 → ℝ := ![0, 1 / 2, 1 / 2, 0, 0, 0]

/-- Here the correction restores the total and gives the linear interpolation. -/
example : fixWater 1e-8 1 1 1 after linearAfter 0 1 = linearAfter := by
  funext i
  fin_cases i <;> norm_num [fixWater, limitIncrement, increment, correctionWeight, scaleOf, total, after_eq,
    linearAfter, Fin.sum_univ_six, Matrix.cons_val]

/-- Five points on a circle with water at two of them, for a wind that is not uniform: the departure points are
1/2, 1, 3/2, 4 and 9/2. This is the cubic interpolation with the limiter. -/
noncomputable def cubicFive : Fin 5 → ℝ := ![1 / 2, 1, 9 / 16, 1, 1 / 2]

/-- The linear one. -/
noncomputable def linearFive : Fin 5 → ℝ := ![1 / 2, 1, 1 / 2, 1, 1 / 2]

/-- The value 9/16 comes from the points 0 to 3, with values 0, 1, 0 and 0. -/
example : limit 1 0 (weightedValue (cubicWeight (fun k : Fin 4 => ((k : ℕ) : ℝ)) (3 / 2)) ![0, 1, 0, 0])
    = cubicFive 2 := by
  norm_num [weightedValue, cubicWeight, limit, cubicFive, Fin.prod_univ_four, Matrix.cons_val]

/-- **The limiter can stop the correction.** The total was 2 before and 57/16 after advection. Only one value may
change, and it cannot fall below zero. So the total stays at 3. -/
theorem total_five : total 1 (fixWater 1e-8 2 1 1 cubicFive linearFive 0 1) = 3 := by
  rw [total, Fin.sum_univ_five]
  norm_num [fixWater, limitIncrement, increment, correctionWeight, scaleOf, total, cubicFive, linearFive,
    Fin.sum_univ_five, Matrix.cons_val]

/-- The general theorem on this case. -/
example : total 1 (fixWater 1e-8 2 1 1 cubicFive linearFive 0 1) ∈ Set.uIcc 2 (total 1 cubicFive) :=
  fixWater_total (fun _ => zero_le_one) (fun i => by fin_cases i <;> norm_num [cubicFive, Matrix.cons_val])
    fun i => by fin_cases i <;> norm_num [cubicFive, Matrix.cons_val]

/-- **Spectral truncation can change the mean pressure.** At two points, keep only the mean of the logarithm: the
pressures 1 and 4 both become 2, so the mean changes from 5/2 to 2. -/
example : total ![1 / 2, 1 / 2] (fun _ : Fin 2 => Real.exp ((Real.log 1 + Real.log 4) / 2)) = 2
    ∧ total ![1 / 2, 1 / 2] ![1, 4] = (5 / 2 : ℝ) := by
  have : Real.exp ((Real.log 1 + Real.log 4) / 2) = 2 := by
    rw [Real.log_one, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log two_pos]
  constructor
  · rw [total, Fin.sum_univ_two, this]; norm_num
  · norm_num [total, Fin.sum_univ_two]

/-- Surface pressure with a mean that grew by one per cent. -/
example : scalePressure ![1 / 2, 1 / 2] ![100000, 100000] ![101500, 100500]
    = ![101500 / 1.01, (100500 / 1.01 : ℝ)] := by
  funext i
  fin_cases i <;> norm_num [scalePressure, total, Fin.sum_univ_two, Matrix.cons_val]

end BjerknesTest.MassCorrection

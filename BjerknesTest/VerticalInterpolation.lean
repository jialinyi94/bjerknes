module

import Bjerknes.Advection.Weno
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the vertical weights and the six-level interpolation
-/

open Bjerknes.Advection Polynomial

namespace BjerknesTest.VerticalInterpolation

/-- Four unequal levels. -/
noncomputable def four : Fin 4 → ℝ := ![0, 1, 3, 4]
theorem four_mono : StrictMono four := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num [four]

/-- At the largest strength, twice 1/200, the filter makes no new extremes. -/
example {f : Fin 4 → ℝ} (hf : ∀ i, f i ∈ Set.Icc 200 300) (i : Fin 4) : smooth four (1 / 100) f i ∈ Set.Icc 200 300 :=
  smooth_mem four_mono (by norm_num) (by norm_num [four]) (by norm_num [four]) hf i

/-- It damps a wave between levels: at the two inner levels, 1 and -1 become 0.96 and -0.96. -/
example : smooth four (1 / 100) ![-1, 1, -1, 1] = ![-1, 96 / 100, -96 / 100, 1] := by
  funext i
  fin_cases i <;> norm_num [smooth, secondDifference, four, Matrix.cons_val]

/-- Near the top two levels are used, lower down four. -/
example : verticalWeight 19 (fun k => (k : ℝ)) 0 (3 / 2) = ![1 / 2, 1 / 2, 0]
    ∧ verticalWeight 19 (fun k => (k : ℝ)) 5 (13 / 2) = ![9 / 16, 9 / 16, -1 / 16] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [verticalWeight, cubicWeight]

/-- Six unequal levels and a point between the third and the fourth. -/
noncomputable def six : Fin 6 → ℝ := ![0, 1, 3, 4, 6, 7]
theorem six_mono : StrictMono six := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num [six]

example : weno (optimalWeight six (7 / 2)) 2 (partWeights six (7 / 2)) (fun i => six i ^ 3) = (7 / 2) ^ 3 := by
  have h := weno_eval six_mono (t := 7 / 2) (by norm_num [six]) (by norm_num [six]) 2 (p := X ^ 3) (by compute_degree)
  simpa only [eval_pow, eval_X] using h

/-- With power zero also degree five. -/
example : weno (optimalWeight six (7 / 2)) 0 (partWeights six (7 / 2)) (fun i => six i ^ 5) = (7 / 2) ^ 5 := by
  rw [weno_zero six_mono.injective]
  have h := Lagrange.eq_interpolate (s := Finset.univ) (f := (X ^ 5 : ℝ[X])) six_mono.injective.injOn
    (by rw [degree_X_pow]; decide)
  simp only [eval_pow, eval_X] at h
  rw [← h, eval_pow, eval_X]

/-- **With power zero a jump gives a value outside the data**, here below zero; with power two the value stays above
-1/100. -/
example : weno (optimalWeight six (13 / 4)) 0 (partWeights six (13 / 4)) ![0, 0, 0, 0, 1, 1] < -1 / 50
    ∧ -1 / 100 < weno (optimalWeight six (13 / 4)) 2 (partWeights six (13 / 4)) ![0, 0, 0, 0, 1, 1] := by
  constructor <;> norm_num [weno, rawWeight, optimalWeight, partWeights, part, start, roughness, weightedValue,
    cubicWeight, six, Matrix.cons_val]

end BjerknesTest.VerticalInterpolation

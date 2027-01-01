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

/-- The lower bounds of the denominator in double and in single precision. -/
noncomputable def double : ℝ := 100 / 2 ^ 52
noncomputable def single : ℝ := 100 / 2 ^ 23
theorem double_pos : 0 < double := by norm_num [double]
theorem single_pos : 0 < single := by norm_num [single]

example : weno double (optimalWeight six (7 / 2)) 2 (partWeights six (7 / 2)) (fun i => six i ^ 3) = (7 / 2) ^ 3 := by
  have h := weno_eval double_pos six_mono (t := 7 / 2) (by norm_num [six]) (by norm_num [six]) 2 (p := X ^ 3)
    (by compute_degree)
  simpa only [eval_pow, eval_X] using h

/-- With the filter linear fields remain. -/
example : weno double (optimalWeight six (7 / 2)) 2
    (fun k => filterWeights (part k six) (1 / 100) (partWeights six (7 / 2) k)) (fun i => 5 + 2 * six i) = 12 := by
  rw [weno_filter_linear double_pos six_mono (by norm_num [six]) (by norm_num [six])]
  norm_num

/-- With the filter **quadratic fields do not**, not even with power zero. -/
example : weno double (optimalWeight six (7 / 2)) 0
    (fun k => filterWeights (part k six) (1 / 100) (partWeights six (7 / 2) k)) (fun i => six i ^ 2) ≠ (7 / 2) ^ 2 := by
  norm_num [weno, rawWeight, optimalWeight, partWeights, filterWeights, part, start, roughness, weightedValue,
    cubicWeight, six, double, Matrix.cons_val]

/-- A field on 56 points that is cubic in the vertical. -/
example : full56 double unlimited unlimited (pointWeights four (fun _ => 0) (fun _ => 1) 2 (1 / 2))
    (optimalWeight six (7 / 2)) 2 (partWeights six (7 / 2))
    (fun k j i => six k ^ 3 + 2 * four j + six k * (((i : ℕ) - 1 : ℝ))) = (7 / 2) ^ 3 + 4 + 7 / 4 := by
  have h := full56_eval double_pos six_mono (t := 7 / 2) (by norm_num [six]) (by norm_num [six]) 2 (lat := four)
    (west := fun _ => 0) (step := fun _ => 1) (θ := 2) (l := 1 / 2) four_mono.injective (fun _ => one_ne_zero)
    (p := X ^ 3) (q := C 2) (r := X) (s := 0) (by compute_degree) (by simp) (by simp) (by simp)
  simp only [eval_pow, eval_X, eval_C, eval_zero, zero_mul, add_zero, zero_add, mul_one] at h
  rw [h]
  norm_num

/-- With power zero also degree five. -/
example : weno double (optimalWeight six (7 / 2)) 0 (partWeights six (7 / 2)) (fun i => six i ^ 5) = (7 / 2) ^ 5 := by
  rw [weno_zero six_mono.injective _ (by norm_num [double])]
  have h := Lagrange.eq_interpolate (s := Finset.univ) (f := (X ^ 5 : ℝ[X])) six_mono.injective.injOn
    (by rw [degree_X_pow]; decide)
  simp only [eval_pow, eval_X] at h
  rw [← h, eval_pow, eval_X]

/-- **With power zero a jump gives a value outside the data**, here below zero; with power two the value stays above
-1/100. -/
example : weno double (optimalWeight six (13 / 4)) 0 (partWeights six (13 / 4)) ![0, 0, 0, 0, 1, 1] < -1 / 50
    ∧ -1 / 100 < weno double (optimalWeight six (13 / 4)) 2 (partWeights six (13 / 4)) ![0, 0, 0, 0, 1, 1] := by
  constructor <;> norm_num [weno, rawWeight, optimalWeight, partWeights, part, start, roughness, weightedValue,
    cubicWeight, six, double, Matrix.cons_val]

/-- **In single precision power two does not help for values as small as those of water vapour**: a jump of 0.02 is
interpolated as with power zero. -/
example : weno single (optimalWeight six (13 / 4)) 2 (partWeights six (13 / 4)) ![0, 0, 0, 0, 0.02, 0.02]
    = weno single (optimalWeight six (13 / 4)) 0 (partWeights six (13 / 4)) ![0, 0, 0, 0, 0.02, 0.02] := by
  rw [weno_zero six_mono.injective _ (by norm_num [single]), weno_small six_mono.injective _ single_pos]
  intro k
  fin_cases k <;> norm_num [roughness, part, start, single, Matrix.cons_val]

end BjerknesTest.VerticalInterpolation

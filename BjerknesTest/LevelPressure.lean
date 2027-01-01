module

import Bjerknes.Column.LevelPressure
import all BjerknesTest.LayerOperator

/-!
# Examples: pressure inside the layer
-/

open Bjerknes.Column Finset

namespace BjerknesTest.LevelPressure

/-- All hypotheses are met, and both conditions hold for two layers of 500 hPa. -/
example : 0 < twoLevelPressure (fun _ => 50000) 0 ∧
    twoLevelPressure (fun _ => 50000) 0 < twoLevelPressure (fun _ => 50000) 1 ∧
    twoLevelPressure (fun _ => 50000) 1 < twoLevelPressure (fun _ => 50000) 2 :=
  ⟨twoLevel_pressure_pos_iff.2 (by norm_num), twoLevel_pressure_lt (by norm_num) (by norm_num),
    twoLevel_pressure_lt_surface_iff.2 (by norm_num)⟩

/-- Two layers, the lower one twice as thick as the upper one. -/
def dp (j : ℕ) : ℝ := j + 1

/-- Pressure at the two sides, slightly different from the sums 0, 1, 3. -/
noncomputable def sides : ℕ → ℝ
  | 0 => 0
  | 1 => 101 / 100
  | _ => 3

/-- The operator for two layers is exact for constants at the upper level. -/
theorem exact : ∑ j ∈ range 2, twoLevelMatrix 0 j = ∑ _j ∈ range 0, (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ / 2 := by
  norm_num [sum_range_succ, twoLevelMatrix]

/-- All hypotheses of the sufficient condition hold at once. -/
example : integralOfDiff 2 twoLevelMatrix (fun _ => 2) dp 0 ∈ Set.Ioo (sides 0) (sides 1) := by
  refine levelPressure_mem (e := 1 / 100) two_pos (fun _ _ => two_ne_zero) exact ?_ ?_ ?_
  · norm_num [sides]
  · norm_num [sides, dp, sum_range_succ]
  · norm_num [sum_range_succ, rowDefect, twoLevelMatrix, dp, abs_of_pos, abs_of_neg]

/-- With the lower layer 9 times as thick the criterion fails. -/
example : integralOfDiff 2 twoLevelMatrix (fun _ => 2) (fun j => 8 * j + 1) 0
    ∉ Set.Ioo (∑ j ∈ range 0, (8 * (j : ℝ) + 1)) (∑ j ∈ range 1, (8 * (j : ℝ) + 1)) := by
  rw [levelPressure_mem_iff two_pos (fun _ _ => two_ne_zero) exact]
  have h : levelDefect 2 twoLevelMatrix (fun _ => 2) (fun j => 8 * (j : ℝ) + 1) 0
      = -(10289 * 16 / 283360) := by
    simp only [levelDefect, rowDefect, sum_range_succ, range_zero, sum_empty, twoLevelMatrix]
    norm_num
  rw [h]
  norm_num [abs_of_neg]

/-- The default full levels for two layers are those of `TwoLevels`. -/
theorem etaFull_two : etaFull 2 0 = twoLevelPoint 0 ∧ etaFull 2 1 = twoLevelPoint 1 := by
  have hc : Real.cos (Real.pi * (1 / 2)) = 0 := by rw [mul_one_div, Real.cos_pi_div_two]
  constructor <;> norm_num [etaFull, etaHalf, twoLevelPoint, hc]

/-- So the operator with the default levels is the one computed by hand for two layers. -/
theorem layerMatrix_two (v : ℕ → ℝ) (k : Fin 3) :
    integralAbove 2 (layerMatrix 0 (etaFull 2)) v k = integralAbove 2 twoLevelMatrix v k := by
  have e : layerOperator 0 (etaFull 2) = layerOperator 0 twoLevelPoint := by
    have h1 : layerData 0 (etaFull 2) = layerData 0 twoLevelPoint := by
      funext i f
      fin_cases i <;> simp [layerData, etaFull_two]
    have h2 : inputBasis 0 (etaFull 2) = inputBasis 0 twoLevelPoint := by
      funext i
      fin_cases i <;> simp [inputBasis]
    have h3 : outputBasis 0 (etaFull 2) = outputBasis 0 twoLevelPoint := by
      funext i
      fin_cases i <;> simp [outputBasis, outputKnot, etaFull_two]
    have h4 : outputPoint 0 (etaFull 2) = outputPoint 0 twoLevelPoint := by
      funext i
      fin_cases i <;> simp [outputPoint, etaFull_two]
    rw [layerOperator, layerOperator, h1, h2, h3, h4]
  have hv : layerValues 0 v = ![0, v 0, v 1, 0] := by
    funext i
    fin_cases i <;> simp [layerValues]
  rw [integralAbove_layerMatrix v k, e, hv, LayerOperator.layerOperator_two]
  simp [integralAbove, sum_range_succ]

/-- The OpenIFS matrix with a lower layer twice as thick: the defect is not zero and the criterion
holds. -/
example : integralOfDiff 2 (layerMatrix 0 (etaFull 2)) (etaRate 2) dp 0
      ∈ Set.Ioo (∑ j ∈ range 0, dp j) (∑ j ∈ range 1, dp j) ∧
    |levelDefect 2 (layerMatrix 0 (etaFull 2)) (etaRate 2) dp 0| < dp 0 / 2 := by
  have hc : Real.cos (Real.pi * (1 / 2)) = 0 := by rw [mul_one_div, Real.cos_pi_div_two]
  have h0 : etaRate 2 0 = 2 := by norm_num [etaRate, etaHalf, hc]
  have h1 : etaRate 2 1 = 2 := by norm_num [etaRate, etaHalf, hc]
  have h : integralOfDiff 2 (layerMatrix 0 (etaFull 2)) (etaRate 2) dp 0
      ∈ Set.Ioo (∑ j ∈ range 0, dp j) (∑ j ∈ range 1, dp j) := by
    have := layerMatrix_two (fun i => dp i * etaRate 2 i) 0
    rw [integralOfDiff]
    norm_num [integralAbove, sum_range_succ, twoLevelMatrix, dp, h0, h1] at this ⊢
    rw [this]
    norm_num
  exact ⟨h, (layerMatrix_levelPressure_mem_iff (n := 0) two_pos).1 h⟩

/-- From 800 to 1100 hPa for the upper of two layers with `A = 0` and `B = 0, 1/3, 1`. -/
example (ps : ℝ) (h : ps ∈ Set.Icc (80000 : ℝ) 110000) :
    integralOfDiff 2 twoLevelMatrix (fun _ => 2)
      (thickness (fun _ => 0) (fun j => if j = 0 then 1 / 3 else 2 / 3) ps) 0
      ∈ Set.Ioo ((0 : ℝ) + 0 * ps) (0 + 1 / 3 * ps) := by
  have := levelPressure_mem_of_mem_Icc (n := 2) (k := 0) (M := twoLevelMatrix) (r := fun _ => 2)
    (dA := fun _ => 0) (dB := fun j => if j = 0 then 1 / 3 else 2 / 3) (A := fun _ => 0)
    (B := fun j => if j = 0 then 0 else 1 / 3) h
    (by norm_num [integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix, thickness])
    (by norm_num [integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix, thickness])
  simpa using this

end BjerknesTest.LevelPressure

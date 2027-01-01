module

import Bjerknes.Column.LayerOperator
import Bjerknes.Column.TwoLevels

/-!
# Examples: the operator for two and for three layers
-/

open Bjerknes.Column Matrix Finset Set

namespace BjerknesTest.LayerOperator

theorem isLevels_two : IsLevels 0 twoLevelPoint where
  pos := by norm_num [twoLevelPoint]
  lt_one := by norm_num [twoLevelPoint]
  lt_succ i hi := by interval_cases i; norm_num [twoLevelPoint]

/-- With two layers the general operator is the matrix found by hand in `TwoLevels`. -/
theorem layerOperator_two (a b : ℝ) (k : Fin 3) :
    (layerOperator 0 twoLevelPoint *ᵥ ![0, a, b, 0]) k
      = integralAbove 2 twoLevelMatrix (fun j => if j = 0 then a else b) k := by
  obtain ⟨hd, hproj, hval⟩ := layerOperator_spec isLevels_two ![0, a, b, 0]
  set c := fitCoefficients (layerData 0 twoLevelPoint) (inputBasis 0 twoLevelPoint) ![0, a, b, 0]
  set d := projectionCoefficients (layerData 0 twoLevelPoint) (inputBasis 0 twoLevelPoint)
    (outputBasis 0 twoLevelPoint) ![0, a, b, 0]
  have hf : layerFit 0 twoLevelPoint ![0, a, b, 0] = cubic c := by
    funext s
    simp [layerFit, combination, Fin.sum_univ_succ, inputBasis, cubic, c]
    ring
  have hs (v : Fin 4 → ℝ) : combination (outputBasis 0 twoLevelPoint) v = spline v := by
    funext s
    have : outputKnot twoLevelPoint 0 = 1 / 2 := by norm_num [outputKnot, twoLevelPoint]
    simp [combination, Fin.sum_univ_succ, outputBasis, spline, this, truncatedCube]
    ring
  have hg : layerIntegral 0 twoLevelPoint ![0, a, b, 0] = spline d := hs d
  rw [hf] at hd hproj
  rw [hg] at hproj hval
  have h0 : deriv (cubic c) 0 = 0 := by simpa [layerData] using hd 0
  have h1 : deriv (cubic c) 1 = 0 := by simpa [layerData] using hd 3
  have ha : cubic c (twoLevelPoint 0) = a := by simpa [layerData] using hd 1
  have hb : cubic c (twoLevelPoint 1) = b := by simpa [layerData] using hd 2
  have hp : outputPoint 0 twoLevelPoint k = twoLevelPoint k := by
    fin_cases k <;> simp [outputPoint, twoLevelPoint]
  rw [hval, hp, twoLevel_integral h0 h1 (fun v => ?_) k (by omega)]
  · simp [integralAbove, sum_range_succ, ha, hb]
  · refine hproj.orthogonal _ ?_
    rw [← hs v, show combination (outputBasis 0 twoLevelPoint) v
      = ∑ i, v i • outputBasis 0 twoLevelPoint i by funext s; simp [combination]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Full levels of three layers of unequal thickness. -/
noncomputable def three : ℕ → ℝ
  | 0 => 1 / 10
  | 1 => 2 / 5
  | _ => 4 / 5

theorem isLevels_three : IsLevels 1 three where
  pos := by norm_num [three]
  lt_one := by norm_num [three]
  lt_succ i hi := by interval_cases i <;> norm_num [three]

/-- Constant data 2 give 8/10 at the second level. -/
example : (layerOperator 1 three *ᵥ fun i => 2 * layerData 1 three i fun _ => 1) 1 = 8 / 10 := by
  rw [layerOperator_const isLevels_three]
  norm_num [outputPoint, three]

/-- Data that differ between levels are not integrated exactly on the whole column. -/
example : ¬ ∀ s ∈ Icc (0 : ℝ) 1, layerIntegral 1 three ![0, 1, 2, 3, 0] s
    = ∫ t in (0 : ℝ)..s, layerFit 1 three ![0, 1, 2, 3, 0] t := by
  rw [layerIntegral_exact_iff isLevels_three (by simp) (by simp)]
  intro h
  have hd := (layerOperator_spec isLevels_three ![0, 1, 2, 3, 0]).1
  have h1 : layerFit 1 three ![0, 1, 2, 3, 0] (1 / 10) = 1 := by simpa [layerData, three] using hd 1
  have h2 : layerFit 1 three ![0, 1, 2, 3, 0] (2 / 5) = 2 := by simpa [layerData, three] using hd 2
  have := (h (1 / 10) (by norm_num)).trans (h (2 / 5) (by norm_num)).symm
  rw [h1, h2] at this
  norm_num at this

end BjerknesTest.LayerOperator

module

public import Bjerknes.Dynamics.SpectralSolve

/-!
# Example: the whole semi-implicit solve for two layers
-/

@[expose] public section

open Bjerknes.Dynamics Finset

namespace BjerknesTest.SpectralSolve

/-- Two layers of thickness 1 with the full level in the middle. The reference pressure is 3, not the sum
of the thicknesses, only to make the eigenvalues rational. -/
noncomputable def column : Reference 2 where
  M k j := if j < k then 1 else if j = k then 1 / 2 else 0
  R := 1
  κ := 1 / 2
  Tr := 1
  pr := 3
  r _ := 1
  dp _ := 1
  p j := j + 1 / 2

theorem matrix_eq : column.matrix = !![19 / 18, 4 / 9; 4 / 9, 7 / 18] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  norm_num [column, Reference.matrix, siMatrix, siOperator, siGeopotential, siTemperature, siPressure,
    Bjerknes.Column.integralBelow, Bjerknes.Column.integralAbove, sum_range_succ]

theorem eigenvectors : column.matrix * !![2, 1; 1, -2]
    = !![2, 1; 1, -2] * Matrix.diagonal ![23 / 18, 1 / 6] := by
  rw [matrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

theorem inverse : !![2, 1; 1, -2] * !![2 / 5, 1 / 5; 1 / 5, -2 / 5] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem form_nonneg (x : Fin 2 → ℝ) : 0 ≤ ∑ k, (1 : ℝ) * x k * column.matrix.mulVec x k := by
  rw [matrix_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- All hypotheses of `step_solves` hold at once. The matrices are `SIMO` and `SIMI`; the eigenvalues are
`23/18` and `1/6`. -/
example (f h : ℝ) (m N : ℕ) (RZ RD : ℕ → Fin 2 → ℂ) (RT : ℕ → ℕ → ℂ) (Rq : ℕ → ℂ) :
    let lap (n : ℕ) : ℝ := -(n * (n + 1))
    let D := newDivergence column f h lap m N !![2, 1; 1, -2] !![2 / 5, 1 / 5; 1 / 5, -2 / 5]
      ![23 / 18, 1 / 6] RZ RD RT Rq
    SolvesStep column f h lap m N RZ RD RT Rq (postVorticity f m N (initVorticity f m RZ) D) D
      (fun n k => RT n k - h * column.temperature (D n) k) fun n => Rq n - h * column.pressure (D n) :=
  step_solves (W := fun _ => 1) (fun n => neg_nonpos.2 (by positivity)) (fun _ => one_pos)
    form_nonneg inverse eigenvectors

end BjerknesTest.SpectralSolve

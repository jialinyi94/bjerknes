module

import Bjerknes.Dynamics.SpectralSolve

/-!
# Example: the whole semi-implicit solve for one layer
-/

open Bjerknes.Dynamics Finset

namespace BjerknesTest.SpectralSolve

/-- One layer, all constants 1, full level in the middle of the layer. -/
noncomputable def column : Reference 1 where
  M k _ := if k = 0 then 1 / 2 else 1
  R := 1
  κ := 1
  Tr := 1
  pr := 1
  r _ := 1
  dp _ := 1
  p _ := 1 / 2

/-- The vertical matrix is the number 2. -/
theorem matrix_eq : column.matrix = Matrix.diagonal fun _ => 2 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [column, Reference.matrix, siMatrix, siOperator, siGeopotential, siTemperature, siPressure,
    Bjerknes.Column.integralBelow, Bjerknes.Column.integralAbove]

/-- All hypotheses of `step_solves` hold at once, with `SIMO = SIMI = 1` and the eigenvalue 2. -/
example (f h : ℝ) (m N : ℕ) (RZ RD : ℕ → Fin 1 → ℂ) (RT : ℕ → ℕ → ℂ) (Rq : ℕ → ℂ) :
    let lap (n : ℕ) : ℝ := -(n * (n + 1))
    let D := newDivergence column f h lap m N 1 1 (fun _ => 2) RZ RD RT Rq
    SolvesStep column f h lap m N RZ RD RT Rq (postVorticity f m N (initVorticity f m RZ) D) D
      (fun n k => RT n k - h * column.temperature (D n) k) fun n => Rq n - h * column.pressure (D n) :=
  step_solves (W := fun _ => 1) (fun n => neg_nonpos.2 (by positivity)) (fun _ => one_pos)
    (fun x => by
      rw [matrix_eq]
      simp [Matrix.mulVec_diagonal]
      nlinarith [sq_nonneg (x 0)])
    (one_mul 1) (by rw [matrix_eq, mul_one, one_mul])

end BjerknesTest.SpectralSolve

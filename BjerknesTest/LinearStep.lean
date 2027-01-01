module

import Bjerknes.Dynamics.LinearStep
import BjerknesTest.SpectralSolve

/-!
# Examples: a whole step for the linear equations
-/

open Bjerknes.Dynamics Finset BjerknesTest.SpectralSolve

namespace BjerknesTest.LinearStep

noncomputable def lap (n : ℕ) : ℝ := -(n * (n + 1))

/-- From every state a step exists, for every time step, so the theorems are not empty. -/
theorem step_exists (f h : ℝ) (m N : ℕ) (Z D : ℕ → Fin 2 → ℂ) (T : ℕ → ℕ → ℂ) (q : ℕ → ℂ) :
    ∃ Z' D' T' q', LinearStep column f h lap m N Z D T q Z' D' T' q' :=
  ⟨_, _, _, _, step_solves (W := fun _ => 1) (fun n => neg_nonpos.2 (by positivity)) (fun _ => one_pos)
    form_nonneg inverse eigenvectors⟩

/-- In both modes of this column the wind stays bounded, for any time step `2 h`. -/
example (f h : ℝ) (m N : ℕ) {Z D : ℕ → ℕ → Fin 2 → ℂ} {T : ℕ → ℕ → ℕ → ℂ} {q : ℕ → ℕ → ℂ}
    (H : ∀ t, LinearStep column f h lap m N (Z t) (D t) (T t) (q t) (Z (t + 1)) (D (t + 1)) (T (t + 1))
      (q (t + 1))) (i : Fin 2) (t : ℕ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) :
    let v := !![2 / 5, 1 / 5; 1 / 5, -2 / 5] i
    let l := ![23 / 18, 1 / 6] i
    Complex.normSq (project v (Z t n)) + Complex.normSq (project v (D t n))
      ≤ columnEnergy column lap m N v l (Z 0) (D 0) (T 0) (q 0) / (energyWeight n * l) :=
  linearStep_bounded (vecMul_inverse inverse eigenvectors i) (by fin_cases i <;> norm_num)
    (fun n => neg_nonpos.2 (by positivity)) H t hn

end BjerknesTest.LinearStep

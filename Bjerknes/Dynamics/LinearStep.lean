module

public import Bjerknes.Dynamics.SpectralSolve

/-!
# A whole step for the linear equations

The semi-implicit scheme treats the terms that are linear about the reference column as the mean of their
values before and after the step (CY48R1.1, two time levels, `RBT = 1`). Here these are the only terms: those
of `SITNU` and `SIGAM` and the Coriolis terms. This describes small waves on an atmosphere at rest whose
temperature and surface pressure are those of the reference column, without advection, diffusion, friction,
moisture or orography.

* `modeEnergy_eq`: for one vertical mode the step keeps an energy **exactly**, for every time step. It is the
  energy of the wind plus that of the field whose gradient accelerates the wind.
* `linearStep_energy`: so does the step for the whole column, for every real eigenvector of the vertical matrix.
* `linearStep_bounded`: if the eigenvalue is positive, the wind of the mode stays bounded for any number of
  steps and any time step. The bound depends only on the start. So in these equations gravity waves do not
  limit the time step for stability. This is a known property of such schemes.

What this does not say:

* The real temperature differs from the reference. The difference is treated explicitly, and then the scheme
  can be unstable.
* On hybrid levels the full equations of the program, linearised about the same column, differ from `SITNU` and
  `SIGAM` by a discretisation error. The program treats it explicitly. It is not included.
* That the eigenvalues of the matrix of OpenIFS are real and positive is not proved. For an eigenvalue of zero
  there is no bound.
* Long steps are stable, not accurate: they slow the fast waves down.
* Part of the temperature field can have no effect on the pressure gradient. Nothing is said about that part,
  nor about the global mean (`n = 0`) or rounding.
-/

@[expose] public section

namespace Bjerknes.Dynamics

open Finset Complex
open scoped ComplexConjugate

variable {f h : ℝ} {m N : ℕ} {lap : ℕ → ℝ}

section Mode

/-- One step for one vertical mode with eigenvalue `l`: vorticity `z`, divergence `d` and the field `φ`
whose gradient accelerates the wind. Every term is the mean of old and new. -/
def ModeStep (f h : ℝ) (lap : ℕ → ℝ) (m N : ℕ) (l : ℝ) (z d φ z' d' φ' : ℕ → ℂ) : Prop :=
  ∀ n ∈ Icc (max m 1) N,
    rotation f m n * z' n + coupling f m N d' n = conj (rotation f m n) * z n - coupling f m N d n ∧
    rotation f m n * d' n - coupling f m N z' n + h * lap n * φ' n
      = conj (rotation f m n) * d n + coupling f m N z n - h * lap n * φ n ∧
    φ' n + h * (l * d' n) = φ n - h * (l * d n)

/-- Energy of one mode, times its eigenvalue and up to a common factor. With `lap = RLAPDI` it is that of
shallow water whose squared wave speed is `l`. -/
noncomputable def modeEnergy (lap : ℕ → ℝ) (m N : ℕ) (l : ℝ) (z d φ : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Icc (max m 1) N, energyWeight n * (l * (normSq (z n) + normSq (d n)) - lap n * normSq (φ n))

theorem coupling_add (x y : ℕ → ℂ) (n : ℕ) :
    coupling f m N (fun n => x n + y n) n = coupling f m N x n + coupling f m N y n := by
  simp only [coupling, couple]
  split_ifs <;> ring

/-- **The step keeps the energy of the mode exactly**, for every time step. -/
theorem modeEnergy_eq {l : ℝ} {z d φ z' d' φ' : ℕ → ℂ} (H : ModeStep f h lap m N l z d φ z' d' φ') :
    modeEnergy lap m N l z' d' φ' = modeEnergy lap m N l z d φ := by
  have cancel := sum_coupling_cancel f m N (fun n => z n + z' n) fun n => d n + d' n
  rw [← sub_eq_zero, ← sum_sub_distrib] at cancel
  rw [← sub_eq_zero, modeEnergy, modeEnergy, ← sum_sub_distrib, ← mul_zero (-l), ← cancel, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h₁, h₂, h₃⟩ := H n hn
  rw [coupling_add, coupling_add]
  generalize coupling f m N d n = a at *
  generalize coupling f m N d' n = a' at *
  generalize coupling f m N z n = b at *
  generalize coupling f m N z' n = b' at *
  simp only [Complex.ext_iff, rotation, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
    one_re, one_im, ofReal_re, ofReal_im, I_re, I_im] at h₁ h₂ h₃
  simp only [normSq_apply, mul_re, add_re, add_im, conj_re, conj_im]
  obtain ⟨h₁, h₁'⟩ := h₁
  obtain ⟨h₂, h₂'⟩ := h₂
  obtain ⟨h₃, h₃'⟩ := h₃
  linear_combination energyWeight n * (l * ((z n).re + (z' n).re) * h₁ + l * ((z n).im + (z' n).im) * h₁'
    + l * ((d n).re + (d' n).re) * h₂ + l * ((d n).im + (d' n).im) * h₂'
    - lap n * ((φ n).re + (φ' n).re) * h₃ - lap n * ((φ n).im + (φ' n).im) * h₃')

end Mode

section Column

variable {L : ℕ} {S : Reference L}

/-- One step for the whole column: the equations of `SolvesStep` with the old values of the same terms on
the right-hand side. -/
def LinearStep (S : Reference L) (f h : ℝ) (lap : ℕ → ℝ) (m N : ℕ) (Z D : ℕ → Fin L → ℂ)
    (T : ℕ → ℕ → ℂ) (q : ℕ → ℂ) (Z' D' : ℕ → Fin L → ℂ) (T' : ℕ → ℕ → ℂ) (q' : ℕ → ℂ) : Prop :=
  SolvesStep S f h lap m N (fun n k => conj (rotation f m n) * Z n k - coupling f m N (D · k) n)
    (fun n k => conj (rotation f m n) * D n k + coupling f m N (Z · k) n
      - h * lap n * S.geopotential (T n) (q n) k)
    (fun n k => T n k - h * S.temperature (D n) k) (fun n => q n - h * S.pressure (D n)) Z' D' T' q'

/-- Part of a column of layer values that belongs to one vertical mode. `v` is a row of `SIMI`. -/
noncomputable def project (v : Fin L → ℝ) (x : Fin L → ℂ) : ℂ := ∑ j, v j * x j

/-- Energy of a vertical mode of a column, times its eigenvalue `l`. -/
noncomputable def columnEnergy (S : Reference L) (lap : ℕ → ℝ) (m N : ℕ) (v : Fin L → ℝ) (l : ℝ)
    (Z D : ℕ → Fin L → ℂ) (T : ℕ → ℕ → ℂ) (q : ℕ → ℂ) : ℝ :=
  modeEnergy lap m N l (fun n => project v (Z n)) (fun n => project v (D n))
    fun n => project v fun k => S.geopotential (T n) (q n) k

variable {v : Fin L → ℝ} {l : ℝ} {Z D Z' D' : ℕ → Fin L → ℂ} {T T' : ℕ → ℕ → ℂ} {q q' : ℕ → ℂ}

/-- The rows of `SIMI` are eigenvectors from the left if the columns of `SIMO` are eigenvectors. -/
theorem vecMul_inverse {P Q : Matrix (Fin L) (Fin L) ℝ} {l : Fin L → ℝ} (hPQ : P * Q = 1)
    (hP : S.matrix * P = P * Matrix.diagonal l) (i : Fin L) :
    Matrix.vecMul (Q i) S.matrix = l i • Q i := by
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have hQ : Q * S.matrix = Matrix.diagonal l * Q := by
    calc Q * S.matrix = Q * (S.matrix * P) * Q := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = Matrix.diagonal l * Q := by rw [hP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  funext j
  have := congrFun (congrFun hQ i) j
  rwa [Matrix.diagonal_mul] at this

/-- **Each vertical mode keeps its energy exactly.** `v` is a real eigenvector from the left. -/
theorem linearStep_energy (hv : Matrix.vecMul v S.matrix = l • v)
    (H : LinearStep S f h lap m N Z D T q Z' D' T' q') :
    columnEnergy S lap m N v l Z' D' T' q' = columnEnergy S lap m N v l Z D T q := by
  have hB (x : Fin L → ℂ) : project v (applyReal S.matrix x) = l * project v x := by
    simp only [project, applyReal, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hv j)
    simp only [Matrix.vecMul, dotProduct, ofReal_sum, ofReal_mul, Pi.smul_apply, smul_eq_mul] at this
    rw [← mul_assoc, ← this, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hc (X : ℕ → Fin L → ℂ) (n : ℕ) :
      coupling f m N (fun n => project v (X n)) n = ∑ j, v j * coupling f m N (X · j) n :=
    coupling_sum (fun j => (v j : ℂ)) (fun j n => X n j) n
  refine modeEnergy_eq (f := f) (h := h) fun n hn => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H n hn
  beta_reduce at h₁ h₂ h₃ h₄
  -- The step for the pressure gradient, from those for temperature and surface pressure.
  have hφ (k : Fin L) : S.geopotential (T' n) (q' n) k + h * applyReal S.matrix (D' n) k
      = S.geopotential (T n) (q n) k - h * applyReal S.matrix (D n) k := by
    have e (U : ℕ → ℂ) (p : ℂ) (x : Fin L → ℂ) (a : ℂ) :
        S.geopotential (fun j => U j - a * S.temperature x j) (p - a * S.pressure x) k
          = S.geopotential U p k - a * applyReal S.matrix x k := by
      rw [S.geopotential_sub, S.geopotential_response]
    rw [← e (T n) (q n) (D n) h, ← h₄, S.geopotential_congr _ (T' := fun j => T' n j + h * S.temperature (D' n) j)
      fun j hj => (h₃ j hj).symm]
    have := e (T' n) (q' n) (D' n) (-h)
    simp only [neg_mul, sub_neg_eq_add] at this
    exact this.symm
  rw [hc, hc, hc, hc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [project, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by linear_combination (v j : ℂ) * h₁ j
  · simp only [project, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by linear_combination (v j : ℂ) * h₂ j
  · rw [← hB, ← hB]
    simp only [project, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := hφ j
    linear_combination (v j : ℂ) * this

/-- **In these equations gravity waves do not limit the time step for stability.** In a mode with a positive
eigenvalue the wind stays below a bound that depends only on the start, for any number of steps and any
time step. -/
theorem linearStep_bounded (hv : Matrix.vecMul v S.matrix = l • v) (hl : 0 < l) (hlap : ∀ n, lap n ≤ 0)
    {Z D : ℕ → ℕ → Fin L → ℂ} {T : ℕ → ℕ → ℕ → ℂ} {q : ℕ → ℕ → ℂ}
    (H : ∀ t, LinearStep S f h lap m N (Z t) (D t) (T t) (q t) (Z (t + 1)) (D (t + 1)) (T (t + 1)) (q (t + 1)))
    (t : ℕ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) :
    normSq (project v (Z t n)) + normSq (project v (D t n))
      ≤ columnEnergy S lap m N v l (Z 0) (D 0) (T 0) (q 0) / (energyWeight n * l) := by
  have hE : columnEnergy S lap m N v l (Z t) (D t) (T t) (q t)
      = columnEnergy S lap m N v l (Z 0) (D 0) (T 0) (q 0) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [linearStep_energy hv (H t), ih]
  have pos {n : ℕ} (hn : n ∈ Icc (max m 1) N) : 0 < energyWeight n :=
    energyWeight_pos (by have := (Finset.mem_Icc.1 hn).1; omega)
  have term (j : ℕ) : 0 ≤ -lap j * normSq (project v fun k => S.geopotential (T t j) (q t j) k) :=
    mul_nonneg (neg_nonneg.2 (hlap j)) (normSq_nonneg _)
  rw [le_div_iff₀ (mul_pos (pos hn) hl), ← hE, columnEnergy, modeEnergy]
  refine le_trans ?_ (single_le_sum (fun j hj => ?_) hn)
  · have := mul_nonneg (pos hn).le (term n)
    linarith
  · have := normSq_nonneg (project v (Z t j))
    have := normSq_nonneg (project v (D t j))
    have := term j
    have := pos hj
    exact mul_nonneg this.le (by nlinarith)

end Column

end Bjerknes.Dynamics

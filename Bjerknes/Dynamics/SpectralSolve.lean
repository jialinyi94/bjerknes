module

public import Bjerknes.Dynamics.Pentadiagonal

/-!
# The semi-implicit solve in spectral space

`SPCM` calls `SPCIMPFINIT`, `SPCSI` and `SPCIMPFPOST` in turn (`arpifs/adiab`, CY48R1.1, default branch
`LIMPF = .TRUE.`, `LSIDG = .FALSE.`). This file puts them together for one zonal wavenumber. `h` is half the time step (`ZBDT`) and `lap n` is `RLAPDI(n)`.

1. Right-hand side of the divergence: `RD - h lap γ(RT, Rq)`, plus the vorticity term of `SPCIMPFINIT`.
2. To vertical modes with `SIMI`, one pentadiagonal system for each mode, and back with `SIMO`.
3. Temperature and surface pressure from the new divergence with `SITNU`. `SPCIMPFPOST` gives the vorticity.

* `modes_solve`: step 2 solves the system for the divergence, if the columns of `SIMO` are eigenvectors
  with eigenvalues that are not negative, and `SIMI` is its inverse.
* `eigenvalue_nonneg`: an eigenvalue cannot be negative if the weighted form of the matrix is not.
* `step_solves`: **the result satisfies all four implicit equations**, for vorticity, divergence,
  temperature and surface pressure, for every wavenumber except the global mean.

For `m = 0` the global means (`n = 0`) are left out. The divergence is zero there, so the program leaves the
means of temperature and surface pressure unchanged. The values that the definitions here give at `n = 0`
have no meaning.

`SUSI` computes the eigenvectors numerically and stops if an eigenvalue is not real. Its message says "not
all real > 0", but it does not look at the sign.

Not proved for the matrix of OpenIFS: that it has a full set of real eigenvectors, that the layer weights
are positive, and that the weighted form is not negative. The last two are computed for six sets of levels
(`vertical/results.md`).
-/

@[expose] public section

namespace Bjerknes.Dynamics

open Finset Complex

section Modes

variable {ι : Type*} [Fintype ι] {f : ℝ} {m N : ℕ} {c : ℕ → ℝ} {B P Q : Matrix ι ι ℝ} {l W : ι → ℝ}

theorem coupling_sum (a : ι → ℂ) (x : ι → ℕ → ℂ) (n : ℕ) :
    coupling f m N (fun n => ∑ i, a i * x i n) n = ∑ i, a i * coupling f m N (x i) n := by
  simp only [coupling, couple, mul_add, sum_add_distrib, mul_ite, mul_zero]
  congr 1 <;> split_ifs
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp

theorem applyReal_mul (A B : Matrix ι ι ℝ) (x : ι → ℂ) :
    applyReal (A * B) x = applyReal A (applyReal B x) := by
  change ((A * B).map ofRealHom).mulVec x = (A.map ofRealHom).mulVec ((B.map ofRealHom).mulVec x)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

/-- Step 2 of `SPCSI`. `P` is `SIMO`, `Q` is `SIMI` and `l` is `SIVP`. -/
noncomputable def solveByModes (f : ℝ) (m N : ℕ) (c : ℕ → ℝ) (P Q : Matrix ι ι ℝ) (l : ι → ℝ)
    (R : ℕ → ι → ℂ) (n : ℕ) : ι → ℂ :=
  applyReal P fun i => simplico f m N c (l i) (fun n => applyReal Q (R n) i) n

/-- **The solve by vertical modes is correct.** -/
theorem modes_solve [DecidableEq ι] (hc : ∀ n, c n ≤ 0) (hl : ∀ i, 0 ≤ l i) (hPQ : P * Q = 1)
    (hB : B * P = P * Matrix.diagonal l) (R : ℕ → ι → ℂ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) (k : ι) :
    rotation f m n * solveByModes f m N c P Q l R n k
      + coupling f m N (fun j => coupling f m N (solveByModes f m N c P Q l R · k) j
        / rotation f m j) n
      - c n * applyReal B (solveByModes f m N c P Q l R n) k = R n k := by
  let x (i : ι) : ℕ → ℂ := simplico f m N c (l i) fun n => applyReal Q (R n) i
  have hx (i : ι) := simplico_solves (f := f) (m := m) (N := N) (l := l i)
    (fun n => mul_nonpos_of_nonpos_of_nonneg (hc n) (hl i)) (fun n => applyReal Q (R n) i) hn
  have h₁ : coupling f m N (fun j => coupling f m N (solveByModes f m N c P Q l R · k) j
      / rotation f m j) n
      = ∑ i, P k i * coupling f m N (fun j => coupling f m N (x i) j / rotation f m j) n := by
    rw [← coupling_sum]
    congr 1
    funext j
    have := coupling_sum (f := f) (m := m) (N := N) (fun i => (P k i : ℂ)) x j
    rw [show (solveByModes f m N c P Q l R · k) = fun n => ∑ i, P k i * x i n from rfl, this, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : applyReal B (solveByModes f m N c P Q l R n) k = ∑ i, P k i * (l i * x i n) := by
    rw [show solveByModes f m N c P Q l R n = applyReal P fun i => x i n from rfl, ← applyReal_mul, hB,
      applyReal]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal]; push_cast; ring
  have h₃ : R n k = ∑ i, P k i * applyReal Q (R n) i := by
    have := congrFun (applyReal_mul P Q (R n)) k
    rw [hPQ] at this
    rw [← show applyReal P (applyReal Q (R n)) k = ∑ i, P k i * applyReal Q (R n) i from rfl, ← this]
    simp [applyReal, Matrix.one_apply, apply_ite Complex.ofReal]
  rw [h₁, h₂, h₃, show solveByModes f m N c P Q l R n k = ∑ i, P k i * x i n from rfl]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hx i]
  ring

/-- **No eigenvalue is negative** if the weighted form of the matrix is not. -/
theorem eigenvalue_nonneg (hW : ∀ k, 0 < W k) (hB : ∀ x : ι → ℝ, 0 ≤ ∑ k, W k * x k * B.mulVec x k)
    {v : ι → ℝ} (hv : v ≠ 0) {a : ℝ} (h : B.mulVec v = a • v) : 0 ≤ a := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  have pos : 0 < ∑ k, W k * v k ^ 2 :=
    sum_pos' (fun k _ => mul_nonneg (hW k).le (sq_nonneg _))
      ⟨k, mem_univ k, mul_pos (hW k) (sq_pos_of_ne_zero hk)⟩
  have := hB v
  rw [h, show ∑ k, W k * v k * (a • v) k = a * ∑ k, W k * v k ^ 2 by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp; ring] at this
  exact nonneg_of_mul_nonneg_left this pos

end Modes

section Step

open Bjerknes.Column

variable {L : ℕ}

/-- A column of layer values, continued by zero. -/
def extend (x : Fin L → ℂ) (j : ℕ) : ℂ := if h : j < L then x ⟨j, h⟩ else 0

/-- The constants of the reference column. The program needs `pr` and every `p j` to be non-zero. -/
structure Reference (L : ℕ) where
  /-- Matrix of `VERDISINT`. -/
  M : ℕ → ℕ → ℝ
  /-- `RD`. -/
  R : ℝ
  /-- `RKAPPA`. -/
  κ : ℝ
  /-- `SITR`. -/
  Tr : ℝ
  /-- `SIPR`. -/
  pr : ℝ
  /-- `VFE_RDETAH`. -/
  r : ℕ → ℝ
  /-- `SIDELP`. -/
  dp : ℕ → ℝ
  /-- `SITLAF`. -/
  p : ℕ → ℝ

namespace Reference

variable (S : Reference L)

/-- `SITNU`: temperature. -/
noncomputable def temperature (D : Fin L → ℂ) (k : ℕ) : ℂ :=
  siTemperature L (fun k j => (S.M k j : ℂ)) S.κ S.Tr (fun j => S.r j) (fun j => S.dp j)
    (fun j => S.p j) (extend D) k

/-- `SITNU`: logarithm of surface pressure. -/
noncomputable def pressure (D : Fin L → ℂ) : ℂ :=
  siPressure L (fun k j => (S.M k j : ℂ)) S.pr (fun j => S.r j) (fun j => S.dp j) (extend D)

/-- `SIGAM`. -/
noncomputable def geopotential (T : ℕ → ℂ) (q : ℂ) (k : ℕ) : ℂ :=
  siGeopotential L (fun k j => (S.M k j : ℂ)) S.R S.Tr (fun j => S.r j)
    (fun j => (S.dp j : ℂ) / S.p j) T q k

/-- `SIB`. -/
noncomputable def matrix : Matrix (Fin L) (Fin L) ℝ :=
  siMatrix L S.M S.R S.κ S.Tr S.pr S.r S.dp S.p

theorem geopotential_response (D : Fin L → ℂ) (k : Fin L) :
    S.geopotential (S.temperature D) (S.pressure D) k = applyReal S.matrix D k := by
  have hD : D = fun j : Fin L => extend D j := by
    funext j
    simp [extend]
  have hcast : (S.matrix.map fun a => (a : ℂ)) = siMatrix L (fun k j => (S.M k j : ℂ)) S.R S.κ S.Tr
      S.pr (fun j => S.r j) (fun j => S.dp j) fun j => S.p j := by
    ext i j
    simp only [matrix, siMatrix, Matrix.map_apply, Matrix.of_apply, siOperator, siGeopotential,
      siTemperature, siPressure, integralBelow, integralAbove]
    push_cast [apply_ite Complex.ofReal]
    rfl
  have := siMatrix_mulVec (M := fun k j => (S.M k j : ℂ)) (R := S.R) (κ := S.κ) (Tr := S.Tr)
    (pr := S.pr) (r := fun j => S.r j) (dp := fun j => S.dp j) (p := fun j => S.p j) (extend D) k
  rw [← hcast, ← hD] at this
  exact this.symm

theorem geopotential_sub (T T' : ℕ → ℂ) (q q' a : ℂ) (k : ℕ) :
    S.geopotential (fun j => T j - a * T' j) (q - a * q') k
      = S.geopotential T q k - a * S.geopotential T' q' k := by
  have h (k : ℕ) : integralAbove L (fun k j => (S.M k j : ℂ)) (fun j => S.R * (T j - a * T' j)
        * ((S.dp j : ℂ) / S.p j) * S.r j) k
      = integralAbove L (fun k j => (S.M k j : ℂ)) (fun j => S.R * T j * ((S.dp j : ℂ) / S.p j)
          * S.r j) k
        - a * integralAbove L (fun k j => (S.M k j : ℂ)) (fun j => S.R * T' j
          * ((S.dp j : ℂ) / S.p j) * S.r j) k := by
    simp only [integralAbove, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [geopotential, siGeopotential, integralBelow, h]
  ring

theorem geopotential_congr {T T' : ℕ → ℂ} (q : ℂ) (h : ∀ j < L, T j = T' j) (k : ℕ) :
    S.geopotential T q k = S.geopotential T' q k := by
  have e (k : ℕ) : integralAbove L (fun k j => (S.M k j : ℂ)) (fun j => S.R * T j
        * ((S.dp j : ℂ) / S.p j) * S.r j) k
      = integralAbove L (fun k j => (S.M k j : ℂ)) (fun j => S.R * T' j
        * ((S.dp j : ℂ) / S.p j) * S.r j) k :=
    sum_congr rfl fun j hj => by simp only [h j (Finset.mem_range.1 hj)]
  simp only [geopotential, siGeopotential, integralBelow, e]

end Reference

/-- The implicit equations of the step: vorticity `Z`, divergence `D`, temperature `T` and logarithm of
surface pressure `q`, for known right-hand sides. The global mean (`n = 0`) is left out. -/
def SolvesStep (S : Reference L) (f h : ℝ) (lap : ℕ → ℝ) (m N : ℕ) (RZ RD : ℕ → Fin L → ℂ)
    (RT : ℕ → ℕ → ℂ) (Rq : ℕ → ℂ) (Z D : ℕ → Fin L → ℂ) (T : ℕ → ℕ → ℂ) (q : ℕ → ℂ) : Prop :=
  ∀ n ∈ Icc (max m 1) N,
    (∀ k, rotation f m n * Z n k + coupling f m N (D · k) n = RZ n k) ∧
    (∀ k, rotation f m n * D n k - coupling f m N (Z · k) n
      + h * lap n * S.geopotential (T n) (q n) k = RD n k) ∧
    (∀ k < L, T n k + h * S.temperature (D n) k = RT n k) ∧
    q n + h * S.pressure (D n) = Rq n

variable {S : Reference L} {f h : ℝ} {lap : ℕ → ℝ} {m N : ℕ} {RZ RD Z D : ℕ → Fin L → ℂ}
  {RT T : ℕ → ℕ → ℂ} {Rq q : ℕ → ℂ}

/-- Temperature and surface pressure can be removed: what is left are the equations of
`ImplicitCoriolis`, with the pressure gradient of the known fields on the right-hand side. -/
theorem solvesStep_iff : SolvesStep S f h lap m N RZ RD RT Rq Z D T q ↔
    Solves f m N (fun n => h ^ 2 * lap n) S.matrix RZ
      (fun n k => RD n k - h * lap n * S.geopotential (RT n) (Rq n) k) Z D ∧
    ∀ n ∈ Icc (max m 1) N, (∀ k < L, T n k = RT n k - h * S.temperature (D n) k) ∧
      q n = Rq n - h * S.pressure (D n) := by
  have key (n : ℕ) (k : Fin L) (hT : ∀ k < L, T n k = RT n k - h * S.temperature (D n) k)
      (hq : q n = Rq n - h * S.pressure (D n)) : S.geopotential (T n) (q n) k
        = S.geopotential (RT n) (Rq n) k - h * applyReal S.matrix (D n) k := by
    rw [hq, S.geopotential_congr _ hT, S.geopotential_sub, S.geopotential_response]
  constructor
  · intro H
    have hT (n : ℕ) (hn : n ∈ Icc (max m 1) N) (k : ℕ) (hk : k < L) :
        T n k = RT n k - h * S.temperature (D n) k := by
      linear_combination (H n hn).2.2.1 k hk
    have hq (n : ℕ) (hn : n ∈ Icc (max m 1) N) : q n = Rq n - h * S.pressure (D n) := by
      linear_combination (H n hn).2.2.2
    refine ⟨fun n hn k => ⟨(H n hn).1 k, ?_⟩, fun n hn => ⟨hT n hn, hq n hn⟩⟩
    have := (H n hn).2.1 k
    rw [key n k (hT n hn) (hq n hn)] at this
    push_cast
    linear_combination this
  · rintro ⟨H, H'⟩ n hn
    refine ⟨fun k => (H n hn k).1, fun k => ?_, fun k hk => ?_, ?_⟩
    · have := (H n hn k).2
      rw [key n k (H' n hn).1 (H' n hn).2]
      push_cast at this
      linear_combination this
    · rw [(H' n hn).1 k hk]
      ring
    · rw [(H' n hn).2]
      ring

/-- Divergence after `SPCSI`. -/
noncomputable def newDivergence (S : Reference L) (f h : ℝ) (lap : ℕ → ℝ) (m N : ℕ)
    (P Q : Matrix (Fin L) (Fin L) ℝ) (l : Fin L → ℝ) (RZ RD : ℕ → Fin L → ℂ) (RT : ℕ → ℕ → ℂ)
    (Rq : ℕ → ℂ) : ℕ → Fin L → ℂ :=
  solveByModes f m N (fun n => h ^ 2 * lap n) P Q l fun n k =>
    RD n k - h * lap n * S.geopotential (RT n) (Rq n) k
      + coupling f m N (initVorticity f m RZ · k) n

/-- **The program solves the implicit equations**, if the columns of `P` (`SIMO`) are eigenvectors of the
vertical matrix, `Q` (`SIMI`) is the inverse of `P`, every layer has a positive weight and the weighted
form of the matrix is not negative. -/
theorem step_solves {P Q : Matrix (Fin L) (Fin L) ℝ} {l W : Fin L → ℝ} (hlap : ∀ n, lap n ≤ 0)
    (hW : ∀ k, 0 < W k) (hB : ∀ x : Fin L → ℝ, 0 ≤ ∑ k, W k * x k * S.matrix.mulVec x k)
    (hPQ : P * Q = 1) (hP : S.matrix * P = P * Matrix.diagonal l) :
    let D := newDivergence S f h lap m N P Q l RZ RD RT Rq
    SolvesStep S f h lap m N RZ RD RT Rq (postVorticity f m N (initVorticity f m RZ) D) D
      (fun n k => RT n k - h * S.temperature (D n) k) fun n => Rq n - h * S.pressure (D n) := by
  intro D
  have hl (i : Fin L) : 0 ≤ l i := by
    refine eigenvalue_nonneg hW hB (v := fun k => P k i) (fun h0 => ?_) ?_
    · have e : Q * P = 1 := mul_eq_one_comm.1 hPQ
      have := congrFun (congrFun e i) i
      simp [Matrix.mul_apply, fun j => congrFun h0 j] at this
    · funext k
      have := congrFun (congrFun hP k) i
      rw [Matrix.mul_diagonal] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]
      rfl
  refine solvesStep_iff.2 ⟨solves_iff.2 fun n hn k => ⟨rfl, ?_⟩, fun n _ => ⟨fun _ _ => rfl, rfl⟩⟩
  exact modes_solve (fun n => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (hlap n)) hl hPQ hP _ hn k

end Step

end Bjerknes.Dynamics

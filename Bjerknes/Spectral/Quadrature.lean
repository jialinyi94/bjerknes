module

public import Bjerknes.Spectral.Recurrence
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian quadrature

For the polynomials `p n` of a symmetric three-term recurrence and a linear functional `L` that is zero on all of
them but the first:

* `exists_roots_recPoly`: `p N` has `N` different real roots. They are the eigenvalues of the symmetric matrix of
  the recurrence.
* `sum_gaussWeight_eval`: with these roots as nodes, a weighted sum of `N` values **equals `L f` for every
  polynomial `f` of degree below `2 N`**. The weights are positive.
* `sum_gaussWeight_mul`: so the first `N` polynomials are also orthonormal for the sum.

This is classical (Gauss, Christoffel; the link with eigenvalues is known from Golub and Welsch).
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial Finset

variable {e : ℕ → ℝ}

/-- Two linear maps that agree on the first `n` polynomials agree on all polynomials of degree below `n`. -/
theorem eq_of_forall_recPoly (he : ∀ n, 0 < n → e n ≠ 0) {n : ℕ} {L L' : ℝ[X] →ₗ[ℝ] ℝ}
    (h : ∀ k < n, L (recPoly e k) = L' (recPoly e k)) {f : ℝ[X]} (hf : f.degree < n) : L f = L' f := by
  let S : Polynomial.Sequence ℝ := ⟨recPoly e, degree_recPoly he⟩
  have hs := S.span_degreeLT (m := n) fun i _ => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit
  refine LinearMap.eqOn_span (s := S '' Set.Iio n) ?_ (hs ▸ mem_degreeLT.2 hf)
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

/-- The polynomial `p n` is orthogonal to everything of lower degree. -/
theorem functional_mul_of_degree_lt (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hL : ∀ n, 0 < n → L (recPoly e n) = 0) {n : ℕ} {f : ℝ[X]} (hf : f.degree < n) :
    L (recPoly e n * f) = 0 := by
  refine eq_of_forall_recPoly (L := L ∘ₗ LinearMap.mulLeft ℝ (recPoly e n)) (L' := 0) he (fun k hk => ?_) hf
  exact (functional_mul h₀ he L h1 hL n k).trans (ite_eq_right (by omega))

/-- The Christoffel–Darboux identity. -/
theorem sub_mul_sum_recPoly (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (x y : ℝ) (N : ℕ) :
    (x - y) * ∑ n ∈ range N, (recPoly e n).eval x * (recPoly e n).eval y
      = e N * ((recPoly e N).eval x * (recPoly e (N - 1)).eval y
        - (recPoly e (N - 1)).eval x * (recPoly e N).eval y) := by
  induction N with
  | zero => simp [h₀]
  | succ N ih =>
    have hx := congrArg (eval x) (X_mul_recPoly h₀ he N)
    have hy := congrArg (eval y) (X_mul_recPoly h₀ he N)
    simp only [eval_mul, eval_X, eval_add, eval_C] at hx hy
    rw [sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    linear_combination (recPoly e N).eval y * hx - (recPoly e N).eval x * hy

/-- The same identity for two equal arguments. -/
theorem sum_recPoly_sq (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (x : ℝ) (N : ℕ) :
    ∑ n ∈ range N, (recPoly e n).eval x ^ 2
      = e N * ((derivative (recPoly e N)).eval x * (recPoly e (N - 1)).eval x
        - (derivative (recPoly e (N - 1))).eval x * (recPoly e N).eval x) := by
  induction N with
  | zero => simp [h₀]
  | succ N ih =>
    have h := congrArg (eval x) (X_mul_recPoly h₀ he N)
    have h' := congrArg (fun f => eval x (derivative f)) (X_mul_recPoly h₀ he N)
    simp only [derivative_mul, derivative_X, derivative_add, derivative_C, eval_mul, eval_X, eval_add, eval_C,
      zero_mul, zero_add, one_mul] at h h'
    rw [sum_range_succ, ih, Nat.add_sub_cancel]
    linear_combination (recPoly e N).eval x * h' - (derivative (recPoly e N)).eval x * h

/-- The weight at a node. -/
noncomputable def gaussWeight (e : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := (∑ n ∈ range N, (recPoly e n).eval x ^ 2)⁻¹

theorem gaussWeight_pos {N : ℕ} (hN : 0 < N) (x : ℝ) : 0 < gaussWeight e N x := by
  refine inv_pos.2 (sum_pos' (fun n _ => sq_nonneg _) ⟨0, Finset.mem_range.2 hN, ?_⟩)
  simp [recPoly]

/-- **Discrete orthonormality** at the roots of `p N`. -/
theorem sum_gaussWeight_mul (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (h : ∀ j, (recPoly e N).eval (x j) = 0) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j, gaussWeight e N (x j) * ((recPoly e a).eval (x j) * (recPoly e b).eval (x j)) = if a = b then 1 else 0 := by
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j n => (recPoly e n).eval (x j)
  have h1 : Matrix.diagonal (fun j => gaussWeight e N (x j)) * V * V.transpose
      = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, V, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range fun n => (recPoly e n).eval (x i) * (recPoly e n).eval (x j)]
    split_ifs with hij
    · subst hij
      simp only [← sq]
      exact inv_mul_cancel₀ (inv_pos.1 (gaussWeight_pos (e := e) i.pos (x i))).ne'
    · have := sub_mul_sum_recPoly h₀ he (x i) (x j) N
      rw [h i, h j, zero_mul, mul_zero, sub_zero, mul_zero] at this
      rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hx.ne hij)), mul_zero]
  have h1' : V.transpose * (Matrix.diagonal (fun j => gaussWeight e N (x j)) * V) = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h1' ⟨a, ha⟩) ⟨b, hb⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, V, Matrix.of_apply, Fin.mk.injEq] at h2
  rw [← h2]
  exact sum_congr rfl fun j _ => by ring

/-- **Gaussian quadrature with `N` nodes is exact for polynomials of degree below `2 N`.** -/
theorem sum_gaussWeight_eval (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hL : ∀ n, 0 < n → L (recPoly e n) = 0) {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx : Function.Injective x) (h : ∀ j, (recPoly e N).eval (x j) = 0) {f : ℝ[X]} (hf : f.degree < (2 * N : ℕ)) :
    ∑ j, gaussWeight e N (x j) * f.eval (x j) = L f := by
  have hd := degree_recPoly he N
  have hp : recPoly e N ≠ 0 := degree_ne_bot.1 (by rw [hd]; exact WithBot.natCast_ne_bot N)
  have hr : (f % recPoly e N).degree < N := hd ▸ degree_mod_lt f hp
  have hq : (f / recPoly e N).degree < N := by
    rcases eq_or_ne (f / recPoly e N) 0 with h0 | h0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe N
    have hmul : (recPoly e N * (f / recPoly e N)).degree < (2 * N : ℕ) := by
      rw [show recPoly e N * (f / recPoly e N) = f - f % recPoly e N by
        rw [eq_sub_iff_add_eq]; exact EuclideanDomain.div_add_mod f _]
      exact (degree_sub_le _ _).trans_lt (max_lt hf (hr.trans_le (by exact_mod_cast (by omega : N ≤ 2 * N))))
    rw [degree_mul, hd, degree_eq_natDegree h0] at hmul
    rw [degree_eq_natDegree h0]
    norm_cast at hmul ⊢
    omega
  let Q : ℝ[X] →ₗ[ℝ] ℝ := ∑ j, gaussWeight e N (x j) • leval (x j)
  have hQ (f : ℝ[X]) : Q f = ∑ j, gaussWeight e N (x j) * f.eval (x j) := by
    simp [Q, LinearMap.sum_apply]
  have hr' : Q (f % recPoly e N) = L (f % recPoly e N) := by
    refine eq_of_forall_recPoly he (fun k hk => ?_) hr
    have a := sum_gaussWeight_mul h₀ he hx h hk hN
    have b := functional_mul h₀ he L h1 hL k 0
    simp only [recPoly, mul_one, eval_one] at a b
    rw [hQ, a, b]
  rw [← hQ]
  conv_lhs => rw [← EuclideanDomain.div_add_mod f (recPoly e N)]
  conv_rhs => rw [← EuclideanDomain.div_add_mod f (recPoly e N)]
  rw [map_add, map_add, functional_mul_of_degree_lt h₀ he L h1 hL hq, hr', hQ]
  simp [h]

/-! ### The nodes -/

/-- The symmetric matrix of the recurrence. -/
noncomputable def jacobiMatrix (e : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then e j else if (i : ℕ) = j + 1 then e i else 0

theorem isHermitian_jacobiMatrix (e : ℕ → ℝ) (N : ℕ) : (jacobiMatrix e N).IsHermitian := by
  ext i j
  simp only [jacobiMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  split_ifs <;> first | rfl | omega

/-- The matrix acts as the recurrence, on vectors continued with zeros. -/
theorem jacobiMatrix_mulVec (h₀ : e 0 = 0) {N : ℕ} {V : ℕ → ℝ} (hV : V N = 0) (i : Fin N) :
    (jacobiMatrix e N).mulVec (fun j => V j) i = e (i + 1) * V (i + 1) + e i * V (i - 1) := by
  have hi := i.2
  have split (j : ℕ) : (if j = i + 1 then e j else if (i : ℕ) = j + 1 then e i else 0) * V j
      = (if j = i + 1 then e (i + 1) * V (i + 1) else 0) + if (i : ℕ) = j + 1 then e i * V (i - 1) else 0 := by
    split_ifs with h h' h'
    · omega
    · rw [h, add_zero]
    · rw [h', Nat.add_sub_cancel, zero_add]
    · simp
  have h1 : (∑ j ∈ range N, if j = i + 1 then e (i + 1) * V (i + 1) else 0) = e (i + 1) * V (i + 1) := by
    rw [sum_ite_eq' (range N) ((i : ℕ) + 1) fun _ => e (i + 1) * V (i + 1)]
    split_ifs with h
    · rfl
    · rw [show (i : ℕ) + 1 = N by rw [Finset.mem_range] at h; omega, hV, mul_zero]
  have h2 : (∑ j ∈ range N, if (i : ℕ) = j + 1 then e i * V (i - 1) else 0) = e i * V (i - 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, h₀]; simp
    · simp only [show ∀ j, (i : ℕ) = j + 1 ↔ j = i - 1 by omega]
      rw [sum_ite_eq' (range N) ((i : ℕ) - 1) fun _ => e i * V (i - 1), ite_eq_left (Finset.mem_range.2 (by omega))]
  rw [Matrix.mulVec, dotProduct]
  simp only [jacobiMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range fun j => (if j = i + 1 then e j else if (i : ℕ) = j + 1 then e i else 0) * V j,
    sum_congr rfl fun j _ => split j, sum_add_distrib, h1, h2]

/-- An eigenvector is a multiple of the values of the polynomials at the eigenvalue. -/
theorem eq_mul_recPoly (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) {N : ℕ} {V : ℕ → ℝ} {t : ℝ}
    (h : ∀ n < N, t * V n = e (n + 1) * V (n + 1) + e n * V (n - 1)) (n : ℕ) (hn : n ≤ N) :
    V n = V 0 * (recPoly e n).eval t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [recPoly]
    | n + 1 =>
      have hr := congrArg (eval t) (X_mul_recPoly h₀ he n)
      simp only [eval_mul, eval_X, eval_add, eval_C] at hr
      have hv := h n (by omega)
      have i₁ := ih n (by omega) (by omega)
      have i₂ := ih (n - 1) (by omega) (by omega)
      refine mul_left_cancel₀ (he (n + 1) (by omega)) ?_
      linear_combination -hv + V 0 * hr + t * i₁ - e n * i₂

/-- **`p N` has `N` different real roots.** They are the eigenvalues of the symmetric matrix. -/
theorem exists_roots_recPoly (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (N : ℕ) :
    ∃ x : Fin N → ℝ, Function.Injective x ∧ ∀ j, (recPoly e N).eval (x j) = 0 := by
  have hA := isHermitian_jacobiMatrix e N
  let b := hA.eigenvectorBasis
  let t := hA.eigenvalues
  let V (j : Fin N) (n : ℕ) : ℝ := if h : n < N then b j ⟨n, h⟩ else 0
  have hV (j k : Fin N) : V j k = b j k := by simp [V]
  have hVN (j : Fin N) : V j N = 0 := by simp [V]
  have hrec (j : Fin N) : ∀ n ≤ N, V j n = V j 0 * (recPoly e n).eval (t j) := by
    refine eq_mul_recPoly h₀ he fun n hn => ?_
    have h := congrFun (hA.mulVec_eigenvectorBasis j) ⟨n, hn⟩
    have h' := jacobiMatrix_mulVec h₀ (hVN j) ⟨n, hn⟩
    simp only [hV] at h'
    rw [← h']
    refine Eq.trans ?_ h.symm
    simp only [Pi.smul_apply, smul_eq_mul, V, hn, dite_true]
    rfl
  have hinner (i j : Fin N) : ∑ k ∈ range N, V i k * V j k = if i = j then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range fun k => V i k * V j k]
    simp only [hV]
    rw [← orthonormal_iff_ite.1 b.orthonormal i j, PiLp.inner_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hV0 (j : Fin N) : V j 0 ≠ 0 := by
    intro h
    have := hinner j j
    rw [ite_eq_left rfl, sum_eq_zero fun k hk => by
      rw [hrec j k (Finset.mem_range.1 hk).le, h, zero_mul, zero_mul]] at this
    exact zero_ne_one this
  refine ⟨t, fun i j hij => ?_, fun j => ?_⟩
  · by_contra hne
    have h := hinner i j
    rw [ite_eq_right hne, sum_congr rfl fun k hk => by
      rw [hrec i k (Finset.mem_range.1 hk).le, hrec j k (Finset.mem_range.1 hk).le, hij,
        show V i 0 * (recPoly e k).eval (t j) * (V j 0 * (recPoly e k).eval (t j))
          = V i 0 * V j 0 * (recPoly e k).eval (t j) ^ 2 by ring], ← mul_sum] at h
    exact mul_ne_zero (mul_ne_zero (hV0 i) (hV0 j)) (inv_pos.1 (gaussWeight_pos (e := e) i.pos (t j))).ne' h
  · have := hrec j N le_rfl
    rw [hVN] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hV0 j)

end Bjerknes.Spectral

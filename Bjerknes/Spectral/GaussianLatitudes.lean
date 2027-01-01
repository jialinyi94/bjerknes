module

public import Bjerknes.Spectral.Legendre
public import Bjerknes.Spectral.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Gaussian latitudes

OpenIFS places its rows of grid points at the zeros of the Legendre polynomial of degree `N`, where `N` is the
number of rows. (`SUGAW` in `contrib/ectrans/src/trans/internal/`, CY48R1.1.)

* `existsUnique_isGaussian`, `latitude_mem`, `latitude_rev`: there is **exactly one** such set of `N` latitudes. They
  lie between the poles and are symmetric about the equator.
* `sum_latitudeWeight_eval`: the weighted sum over these latitudes is **the exact mean** of every polynomial in the
  sine of latitude of degree below `2 N`. `latitudeWeight_eq` gives the weight in the form of the program.
* `sum_legendre_mul`: so the Legendre functions of one order are **orthonormal on the grid** if the sum of the two
  degrees is below `2 N`. The transform to spectral space rests on this.

The theorems hold for every `N`. The program needs an even `N`: `SETUP_TRANS` stops otherwise, and `SUGAW` itself
does not set the row on the equator.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial Finset

theorem weightedMean_zero : weightedMean 0 = halfIntegral := by
  ext f
  simp [weightedMean, legendreScale]

theorem legendrePoly_ne_zero (N : ℕ) : legendrePoly 0 N ≠ 0 :=
  degree_ne_bot.1 (by rw [legendrePoly, degree_recPoly shiftedEpsilon_ne_zero]; exact WithBot.natCast_ne_bot N)

private theorem card_roots_legendrePoly_le (N : ℕ) : (legendrePoly 0 N).roots.toFinset.card ≤ N :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq
    (natDegree_eq_of_degree_eq_some (degree_recPoly shiftedEpsilon_ne_zero N)))

/-- **The roots lie between the poles.** -/
theorem mem_Ioo_of_isRoot {N : ℕ} {x : ℝ} (h : (legendrePoly 0 N).eval x = 0) : x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hp := legendrePoly_ne_zero N
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 h
  have hg₀ : g ≠ 0 := by rintro rfl; exact hp (by rw [hg, mul_zero])
  have hd : g.degree < N := by
    have := degree_recPoly (e := shiftedEpsilon 0) shiftedEpsilon_ne_zero N
    rw [← legendrePoly, hg, degree_mul, degree_X_sub_C, degree_eq_natDegree hg₀] at this
    rw [degree_eq_natDegree hg₀]
    norm_cast at this ⊢
    omega
  have hz : halfIntegral ((X - C x) * (g * g)) = 0 := by
    have := functional_mul_of_degree_lt shiftedEpsilon_zero shiftedEpsilon_ne_zero (weightedMean 0)
      (by rw [weightedMean_apply, mul_one, legendreScale_sq_mul]) weightedMean_legendrePoly hd
    rwa [← legendrePoly, hg, mul_assoc, weightedMean_zero] at this
  have hgg : g * g ≠ 0 := mul_ne_zero hg₀ hg₀
  constructor
  · by_contra hx
    refine (halfIntegral_pos (mul_ne_zero (X_sub_C_ne_zero x) hgg) fun y hy => ?_).ne' hz
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_nonneg (by linarith [hy.1]) (mul_self_nonneg _)
  · by_contra hx
    have := halfIntegral_pos (neg_ne_zero.2 (mul_ne_zero (X_sub_C_ne_zero x) hgg)) fun y hy => by
      simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C]
      nlinarith [hy.2, mul_self_nonneg (g.eval y)]
    rw [map_neg, hz, neg_zero] at this
    exact this.false

/-- The sines of the Gaussian latitudes from north to south (`PL` of `SUGAW`): the roots of the Legendre
polynomial of degree `N`. -/
def IsGaussian (N : ℕ) (x : Fin N → ℝ) : Prop := StrictAnti x ∧ ∀ j, (legendrePoly 0 N).eval (x j) = 0

/-- **There is exactly one set of Gaussian latitudes.** -/
theorem existsUnique_isGaussian (N : ℕ) : ∃! x, IsGaussian N x := by
  have hp := legendrePoly_ne_zero N
  obtain ⟨y, hy, hy'⟩ := exists_roots_recPoly (e := shiftedEpsilon 0) shiftedEpsilon_zero shiftedEpsilon_ne_zero N
  set R := (legendrePoly 0 N).roots.toFinset
  have hR (t : ℝ) : t ∈ R ↔ (legendrePoly 0 N).eval t = 0 := by simp [R, hp]
  have hcard : R.card = N := by
    refine (card_roots_legendrePoly_le N).antisymm ?_
    have h : (univ.image y).card = N := by rw [card_image_of_injective _ hy, card_univ, Fintype.card_fin]
    exact h.symm.trans_le <| card_le_card fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact (hR _).2 (hy' j)
  refine ⟨fun j => R.orderEmbOfFin hcard j.rev, ⟨fun i j hij => ?_, fun j => ?_⟩, fun x hx => ?_⟩
  · exact (R.orderEmbOfFin hcard).strictMono (Fin.rev_lt_rev.2 hij)
  · exact (hR _).1 (R.orderEmbOfFin_mem hcard _)
  · have := R.orderEmbOfFin_unique hcard (f := fun j => x j.rev) (fun j => (hR _).2 (hx.2 _))
      fun i j hij => hx.1 (Fin.rev_lt_rev.2 hij)
    funext j
    rw [← this]
    simp only [Fin.rev_rev]

/-- `PL` of `SUGAW` and `RMU`: the sines of the Gaussian latitudes, from north to south. -/
noncomputable def latitude (N : ℕ) : Fin N → ℝ := (existsUnique_isGaussian N).choose

theorem isGaussian_latitude (N : ℕ) : IsGaussian N (latitude N) := (existsUnique_isGaussian N).choose_spec.1

variable {N : ℕ}

theorem latitude_mem (j : Fin N) : latitude N j ∈ Set.Ioo (-1 : ℝ) 1 :=
  mem_Ioo_of_isRoot ((isGaussian_latitude N).2 j)

theorem one_sub_latitude_sq_pos (j : Fin N) : 0 < 1 - latitude N j ^ 2 := by
  have := latitude_mem j
  nlinarith [this.1, this.2]

/-- **The latitudes are symmetric about the equator**, so the program computes only the northern half. -/
theorem latitude_rev (j : Fin N) : latitude N j.rev = -latitude N j := by
  have h : IsGaussian N fun j => -latitude N j.rev := by
    refine ⟨fun i j hij => neg_lt_neg ((isGaussian_latitude N).1 (Fin.rev_lt_rev.2 hij)), fun j => ?_⟩
    rw [legendrePoly, eval_neg_recPoly, ← legendrePoly, (isGaussian_latitude N).2, mul_zero]
  have := congrFun ((existsUnique_isGaussian N).unique h (isGaussian_latitude N)) j
  linarith

/-- Every zero of the Legendre polynomial is a Gaussian latitude. -/
theorem legendre_eq_zero_iff {x : ℝ} : legendre 0 N x = 0 ↔ ∃ j, x = latitude N j := by
  have hl : legendre 0 N x = (legendrePoly 0 N).eval x := by simp [legendre, legendreScale]
  have hp := legendrePoly_ne_zero N
  have h : univ.image (latitude N) = (legendrePoly 0 N).roots.toFinset := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      simpa [hp] using (isGaussian_latitude N).2 j
    · rw [card_image_of_injective _ (isGaussian_latitude N).1.injective, card_univ, Fintype.card_fin]
      exact card_roots_legendrePoly_le N
  have hx : x ∈ univ.image (latitude N) ↔ (legendrePoly 0 N).eval x = 0 := by rw [h]; simp [hp]
  rw [hl, ← hx]
  simp [eq_comm]

/-- `PW` of `SUGAW` and `RW`. The weights sum to 1, not to 2 as in most tables. -/
noncomputable def latitudeWeight (N : ℕ) (j : Fin N) : ℝ := gaussWeight (shiftedEpsilon 0) N (latitude N j)

theorem latitudeWeight_pos (j : Fin N) : 0 < latitudeWeight N j := gaussWeight_pos j.pos _

theorem latitudeWeight_rev (j : Fin N) : latitudeWeight N j.rev = latitudeWeight N j := by
  have h (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [latitudeWeight, gaussWeight, latitude_rev, eval_neg_recPoly, mul_pow, h, one_mul]

/-- **The weight of the program.** `ZDLLDN` is the derivative of the normalised Legendre polynomial with respect to
the angle `θ` from the pole. -/
theorem latitudeWeight_eq (j : Fin N) {θ : ℝ} (hθ : Real.cos θ = latitude N j) :
    latitudeWeight N j = (2 * N + 1) / deriv (fun θ => legendre 0 N (Real.cos θ)) θ ^ 2 := by
  have hx := latitude_mem j
  have h₀ := (isGaussian_latitude N).2 j
  have hr := congrArg (eval (latitude N j)) (X_mul_legendrePoly (m := 0) N)
  have hd := congrArg (eval (latitude N j)) (derivative_legendrePoly (m := 0) N)
  have hs : ∑ n ∈ range N, (legendrePoly 0 n).eval (latitude N j) ^ 2 = shiftedEpsilon 0 N
      * ((derivative (legendrePoly 0 N)).eval (latitude N j) * (legendrePoly 0 (N - 1)).eval (latitude N j)
        - (derivative (legendrePoly 0 (N - 1))).eval (latitude N j) * (legendrePoly 0 N).eval (latitude N j)) :=
    sum_recPoly_sq shiftedEpsilon_zero shiftedEpsilon_ne_zero (latitude N j) N
  simp only [eval_mul, eval_X, eval_add, eval_sub, eval_one, eval_pow, eval_C, h₀] at hr hd hs
  have hder : deriv (fun θ => legendre 0 N (Real.cos θ)) θ
      = -((derivative (legendrePoly 0 N)).eval (latitude N j) * Real.sin θ) := by
    have e : (fun θ => legendre 0 N (Real.cos θ)) = (fun x => (legendrePoly 0 N).eval x) ∘ Real.cos := by
      funext t
      simp [legendre, legendreScale]
    rw [e, (((legendrePoly 0 N).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).deriv, hθ]
    ring
  have hsin : Real.sin θ ^ 2 = 1 - latitude N j ^ 2 := by rw [Real.sin_sq, hθ]
  have hpos : 0 < ∑ n ∈ range N, (legendrePoly 0 n).eval (latitude N j) ^ 2 :=
    inv_pos.1 (latitudeWeight_pos j)
  have key : (∑ n ∈ range N, (legendrePoly 0 n).eval (latitude N j) ^ 2) * (2 * N + 1)
      = (derivative (legendrePoly 0 N)).eval (latitude N j) ^ 2 * (1 - latitude N j ^ 2) := by
    rw [hs]
    push_cast at hd
    linear_combination -(derivative (legendrePoly 0 N)).eval (latitude N j) * hd
      - N * (derivative (legendrePoly 0 N)).eval (latitude N j) * hr
  have hw : latitudeWeight N j = (∑ n ∈ range N, (legendrePoly 0 n).eval (latitude N j) ^ 2)⁻¹ := rfl
  rw [hder, neg_sq, mul_pow, hsin, hw, ← key]
  field_simp

/-- **Quadrature over the Gaussian latitudes is exact** for polynomials in `μ` of degree below `2 N`. -/
theorem sum_latitudeWeight_eval {f : ℝ[X]} (hf : f.degree < (2 * N : ℕ)) :
    ∑ j, latitudeWeight N j * f.eval (latitude N j) = (∫ μ in (-1)..1, f.eval μ) / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : f = 0 := degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa using hf))
    simp [this]
  have := sum_gaussWeight_eval shiftedEpsilon_zero shiftedEpsilon_ne_zero (weightedMean 0)
    (by rw [weightedMean_apply, mul_one, legendreScale_sq_mul]) weightedMean_legendrePoly hN
    (isGaussian_latitude N).1.injective (isGaussian_latitude N).2 hf
  rw [weightedMean_zero] at this
  exact this

/-- **The Legendre functions of one order are orthonormal on the Gaussian latitudes** if the sum of the two degrees
is below `2 N`. -/
theorem sum_legendre_mul {m a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) (h : a + b < 2 * N) :
    ∑ j, latitudeWeight N j * (legendre m a (latitude N j) * legendre m b (latitude N j)) = if a = b then 1 else 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  set f : ℝ[X] := C (legendreScale m ^ 2) * ((1 - X ^ 2) ^ m * (legendrePoly m a * legendrePoly m b)) with hf
  have hdf : f.degree < (2 * N : ℕ) := by
    have h₁ : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
    have h₂ : f.natDegree ≤ m * 2 + (a + b) :=
      (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le (natDegree_pow_le_of_le m h₁)
        (natDegree_mul_le_of_le (natDegree_legendrePoly_le a) (natDegree_legendrePoly_le b)))
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : f.natDegree < 2 * N))
  have hmul (j : Fin N) : legendre m (m + a) (latitude N j) * legendre m (m + b) (latitude N j)
      = f.eval (latitude N j) :=
    legendre_mul (by have := latitude_mem j; nlinarith [this.1, this.2]) a b
  simp only [hmul]
  rw [sum_latitudeWeight_eval hdf]
  change halfIntegral f = _
  rw [hf, halfIntegral_C_mul, ← weightedMean_apply, weightedMean_mul]
  simp

end Bjerknes.Spectral

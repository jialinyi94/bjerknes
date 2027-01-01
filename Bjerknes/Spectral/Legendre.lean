module

public import Bjerknes.Spectral.Epsilon
public import Bjerknes.Spectral.Recurrence
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Associated Legendre functions

OpenIFS expands its fields in associated Legendre functions. They are defined here by their recurrence, with
the normalisation of the program: the mean over the sine of latitude `μ` of the square is 1. (`SUPOLF` in
`contrib/ectrans/src/trans/internal/`, CY48R1.1.)

* `integral_legendre_mul`: the functions of one order `m` are **orthonormal**.
* `mul_legendre`, `hasDerivAt_legendre`: multiplication by `μ` and the derivative couple only the neighbours
  `n - 1` and `n + 1`. The coefficients are `REPSNM`.

These are classical facts. The proof of orthogonality does not use the differential equation of second
order, only the recurrence and one integration by parts.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial Finset
open scoped Interval

/-- The coefficients of the recurrence for zonal wavenumber `m`, counted from `n = m`. -/
noncomputable def shiftedEpsilon (m k : ℕ) : ℝ := epsilon m (m + k)

/-- The polynomial factor of the Legendre function of degree `m + k` and order `m`, with value 1 at `k = 0`. -/
noncomputable def legendrePoly (m k : ℕ) : ℝ[X] := recPoly (shiftedEpsilon m) k

variable {m : ℕ}

theorem shiftedEpsilon_zero : shiftedEpsilon m 0 = 0 := epsilon_self m

theorem shiftedEpsilon_ne_zero (k : ℕ) (hk : 0 < k) : shiftedEpsilon m k ≠ 0 :=
  (epsilon_pos (by omega)).ne'

theorem natDegree_legendrePoly_le (k : ℕ) : (legendrePoly m k).natDegree ≤ k :=
  (natDegree_eq_of_degree_eq_some (degree_recPoly shiftedEpsilon_ne_zero k)).le

theorem X_mul_legendrePoly (k : ℕ) : X * legendrePoly m k
    = C (shiftedEpsilon m (k + 1)) * legendrePoly m (k + 1) + C (shiftedEpsilon m k) * legendrePoly m (k - 1) :=
  X_mul_recPoly shiftedEpsilon_zero shiftedEpsilon_ne_zero k

/-- Derivative of the polynomial factor, in the form that suits the induction. -/
theorem derivative_legendrePoly_aux (k : ℕ) : (1 - X ^ 2) * derivative (legendrePoly m k)
    = C (2 * m + k + 1 : ℝ) * (X * legendrePoly m k)
      - C ((2 * m + 2 * k + 1) * shiftedEpsilon m (k + 1)) * legendrePoly m (k + 1) := by
  have r := X_mul_legendrePoly (m := m)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have h := r 0
      rw [shiftedEpsilon_zero, C_0, zero_mul, add_zero] at h
      rw [C_mul, mul_assoc, ← h]
      simp [legendrePoly, recPoly]
    | k + 1 =>
      refine mul_left_cancel₀ (C_ne_zero.2 (shiftedEpsilon_ne_zero (m := m) (k + 1) (by omega))) ?_
      have d₁ := congrArg derivative (r k)
      have d₂ := ih k (by omega)
      have d₃ : C (shiftedEpsilon m k) * ((1 - X ^ 2) * derivative (legendrePoly m (k - 1)))
          = C (shiftedEpsilon m k) * (C (2 * m + k : ℝ) * (X * legendrePoly m (k - 1))
            - C ((2 * m + 2 * k - 1) * shiftedEpsilon m k) * legendrePoly m k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [shiftedEpsilon_zero]
        · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, ih k (by omega)]
          push_cast
          ring_nf
      have rel : C (2 * m + 2 * k + 3 : ℝ) * C (shiftedEpsilon m (k + 1)) ^ 2
          = C (2 * m + 2 * k - 1 : ℝ) * C (shiftedEpsilon m k) ^ 2 + 1 := by
        have := epsilon_succ_sq (m := m) (n := m + k) (by omega)
        rw [← C_pow, ← C_pow, ← C_mul, ← C_mul, ← C_1, ← C_add]
        congr 1
        push_cast at this
        simp only [shiftedEpsilon, ← add_assoc]
        linear_combination this
      have r₁ := r (k + 1)
      simp only [derivative_mul, derivative_X, derivative_add, derivative_C, zero_mul, zero_add, one_mul] at d₁
      simp only [Nat.add_sub_cancel] at r₁
      push_cast
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at d₂ d₃ rel ⊢
      linear_combination -(1 - X ^ 2) * d₁ + X * d₂ - d₃ + (2 * C (m : ℝ) + C (k : ℝ)) * X * r k
        - (2 * C (m : ℝ) + 2 * C (k : ℝ) + 3) * C (shiftedEpsilon m (k + 1)) * r₁ - legendrePoly m k * rel

/-- Derivative of the polynomial factor. -/
theorem derivative_legendrePoly (k : ℕ) : (1 - X ^ 2) * derivative (legendrePoly m k)
    = C ((2 * m + k + 1) * shiftedEpsilon m k) * legendrePoly m (k - 1)
      - C (k * shiftedEpsilon m (k + 1)) * legendrePoly m (k + 1) := by
  rw [derivative_legendrePoly_aux, X_mul_legendrePoly]
  simp only [map_add, map_mul, map_ofNat, map_one]
  ring

/-! ### Integrals -/

/-- Half the integral from -1 to 1: the mean over the sine of latitude. -/
noncomputable def halfIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := (∫ x in (-1)..1, f.eval x) / 2
  map_add' f g := by
    simp only [eval_add]
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)]
    ring
  map_smul' c f := by
    simp only [eval_smul, smul_eq_mul, intervalIntegral.integral_const_mul, RingHom.id_apply]
    ring

theorem halfIntegral_derivative (f : ℝ[X]) :
    halfIntegral (derivative f) = (f.eval 1 - f.eval (-1)) / 2 := by
  change (∫ x in (-1)..1, (derivative f).eval x) / 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.hasDerivAt x)
    ((derivative f).continuous.intervalIntegrable _ _)]

theorem halfIntegral_C_mul (c : ℝ) (f : ℝ[X]) : halfIntegral (C c * f) = c * halfIntegral f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- A polynomial that is not zero and not negative between -1 and 1 has a positive mean. -/
theorem halfIntegral_pos {f : ℝ[X]} (hf : f ≠ 0) (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f.eval x) :
    0 < halfIntegral f := by
  obtain ⟨x, hx, hx'⟩ := ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff
    f.roots.toFinset.finite_toSet).nonempty
  have hx'' : f.eval x ≠ 0 := by simpa [hf] using hx'
  exact half_pos (intervalIntegral.integral_pos (by norm_num) f.continuous.continuousOn
    (fun y hy => h y (Set.Ioc_subset_Icc_self hy)) ⟨x, hx, lt_of_le_of_ne (h x hx) hx''.symm⟩)

/-- The value of the normalised Legendre function with `n = m` on the equator. -/
noncomputable def legendreScale (m : ℕ) : ℝ := ∏ k ∈ range m, √((2 * k + 3) / (2 * k + 2))

theorem legendreScale_sq_mul (m : ℕ) : legendreScale m ^ 2 * halfIntegral ((1 - X ^ 2) ^ m) = 1 := by
  induction m with
  | zero =>
    have := halfIntegral_derivative X
    rw [derivative_X] at this
    simp [legendreScale, this]
  | succ m ih =>
    have h := halfIntegral_derivative (X * (1 - X ^ 2) ^ (m + 1))
    have e : derivative (X * (1 - X ^ 2 : ℝ[X]) ^ (m + 1))
        = C (2 * m + 3 : ℝ) * (1 - X ^ 2) ^ (m + 1) - C (2 * m + 2 : ℝ) * (1 - X ^ 2) ^ m := by
      simp only [derivative_mul, derivative_X, derivative_pow, derivative_sub, derivative_one, map_add, map_mul,
        map_ofNat, map_natCast, Nat.add_sub_cancel]
      push_cast
      ring
    rw [e, map_sub, halfIntegral_C_mul, halfIntegral_C_mul] at h
    norm_num at h
    rw [legendreScale, prod_range_succ, mul_pow, Real.sq_sqrt (by positivity), ← legendreScale]
    field_simp
    linear_combination legendreScale m ^ 2 * h + (2 * m + 2 : ℝ) * ih

/-- The mean with weight `(1 - μ ^ 2) ^ m`, scaled so that the mean of 1 is 1. -/
noncomputable def weightedMean (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  legendreScale m ^ 2 • halfIntegral ∘ₗ LinearMap.mulLeft ℝ ((1 - X ^ 2) ^ m)

theorem weightedMean_apply (f : ℝ[X]) :
    weightedMean m f = legendreScale m ^ 2 * halfIntegral ((1 - X ^ 2) ^ m * f) := rfl

/-- Integration by parts. -/
theorem weightedMean_derivative (f : ℝ[X]) :
    weightedMean m ((1 - X ^ 2) * derivative f) = (2 * m + 2) * weightedMean m (X * f) := by
  have h := halfIntegral_derivative ((1 - X ^ 2) ^ (m + 1) * f)
  have e : derivative ((1 - X ^ 2 : ℝ[X]) ^ (m + 1) * f)
      = (1 - X ^ 2) ^ m * ((1 - X ^ 2) * derivative f) - C (2 * m + 2 : ℝ) * ((1 - X ^ 2) ^ m * (X * f)) := by
    simp only [derivative_mul, derivative_X, derivative_pow, derivative_sub, derivative_one, map_add, map_mul,
      map_ofNat, map_natCast, Nat.add_sub_cancel]
    push_cast
    ring
  rw [e, map_sub, halfIntegral_C_mul] at h
  norm_num at h
  rw [weightedMean_apply, weightedMean_apply]
  linear_combination legendreScale m ^ 2 * h

theorem weightedMean_legendrePoly (k : ℕ) (hk : 0 < k) : weightedMean m (legendrePoly m k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := weightedMean_derivative (m := m) (legendrePoly m k)
    have zero : (k - 1 : ℝ) * (shiftedEpsilon m k * weightedMean m (legendrePoly m (k - 1))) = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [shiftedEpsilon_zero]
      · rcases eq_or_ne k 1 with rfl | hk'
        · simp
        · rw [ih (k - 1) (by omega) (by omega), mul_zero, mul_zero]
    rw [derivative_legendrePoly, X_mul_legendrePoly, map_sub, map_add] at h
    simp only [← smul_eq_C_mul, map_smul, smul_eq_mul] at h
    have : ((k : ℝ) + 2 * m + 2) * shiftedEpsilon m (k + 1) ≠ 0 :=
      mul_ne_zero (by positivity) (shiftedEpsilon_ne_zero _ (by omega))
    refine (mul_eq_zero.1 ?_).resolve_left this
    linear_combination -h + zero

/-- The polynomial factors are orthonormal for the weighted mean. -/
theorem weightedMean_mul (a b : ℕ) :
    weightedMean m (legendrePoly m a * legendrePoly m b) = if a = b then 1 else 0 :=
  functional_mul shiftedEpsilon_zero shiftedEpsilon_ne_zero (weightedMean m)
    (by rw [weightedMean_apply, mul_one, legendreScale_sq_mul]) weightedMean_legendrePoly a b

/-! ### The functions -/

/-- The associated Legendre function of degree `n` and order `m` of `SUPOLF`: positive near `μ = 1`, and the
mean of its square over `μ` is 1. -/
noncomputable def legendre (m n : ℕ) (μ : ℝ) : ℝ :=
  if m ≤ n then legendreScale m * √(1 - μ ^ 2) ^ m * (legendrePoly m (n - m)).eval μ else 0

theorem legendre_add (m k : ℕ) (μ : ℝ) :
    legendre m (m + k) μ = legendreScale m * √(1 - μ ^ 2) ^ m * (legendrePoly m k).eval μ := by
  simp [legendre]

theorem legendre_neg {n : ℕ} (h : m ≤ n) (μ : ℝ) : legendre m n (-μ) = (-1) ^ (n - m) * legendre m n μ := by
  simp only [legendre, h, ite_true, neg_sq, legendrePoly, eval_neg_recPoly]
  ring

theorem legendre_self_pos (m : ℕ) {μ : ℝ} (h : μ ^ 2 < 1) : 0 < legendre m m μ := by
  have h₁ : 0 < √(1 - μ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h₂ : 0 < legendreScale m := prod_pos fun k _ => Real.sqrt_pos.2 (by positivity)
  have := legendre_add m 0 μ
  simp only [add_zero, legendrePoly, recPoly, Polynomial.eval_one, mul_one] at this
  rw [this]
  positivity

theorem legendre_of_lt {n : ℕ} (h : n < m) (μ : ℝ) : legendre m n μ = 0 := by
  simp [legendre, h]

/-- Products of two functions of the same order are polynomials. -/
theorem legendre_mul {μ : ℝ} (hμ : μ ^ 2 ≤ 1) (a b : ℕ) : legendre m (m + a) μ * legendre m (m + b) μ
    = (C (legendreScale m ^ 2) * ((1 - X ^ 2) ^ m * (legendrePoly m a * legendrePoly m b))).eval μ := by
  have : (√(1 - μ ^ 2) ^ m) ^ 2 = (1 - μ ^ 2) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by linarith)]
  simp only [legendre_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  rw [← this]
  ring

/-- **The Legendre functions of one order are orthonormal.** -/
theorem integral_legendre_mul {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) :
    (∫ μ in (-1)..1, legendre m a μ * legendre m b μ) / 2 = if a = b then 1 else 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  have e : (∫ μ in (-1)..1, legendre m (m + a) μ * legendre m (m + b) μ) / 2
      = weightedMean m (legendrePoly m a * legendrePoly m b) := by
    rw [weightedMean_apply, ← halfIntegral_C_mul]
    change _ = (∫ x in (-1 : ℝ)..1, eval x _) / 2
    congr 1
    refine intervalIntegral.integral_congr fun μ hμ => legendre_mul ?_ a b
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hμ
    nlinarith
  rw [e, weightedMean_mul]
  simp

private theorem epsilon_succ_mul_of_lt {n : ℕ} (h : n < m) (μ : ℝ) :
    epsilon m (n + 1) * legendre m (n + 1) μ = 0 := by
  rcases eq_or_ne (n + 1) m with e | e
  · rw [e, epsilon_self, zero_mul]
  · rw [legendre_of_lt (by omega), mul_zero]

theorem epsilon_mul_pred (k : ℕ) (μ : ℝ) : epsilon m (m + k) * legendre m (m + k - 1) μ
    = shiftedEpsilon m k * (legendreScale m * √(1 - μ ^ 2) ^ m * (legendrePoly m (k - 1)).eval μ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [shiftedEpsilon_zero]
  · rw [show m + k - 1 = m + (k - 1) by omega, legendre_add, shiftedEpsilon]

/-- **The recurrence**: multiplication by the sine of latitude. -/
theorem mul_legendre (m n : ℕ) (μ : ℝ) : μ * legendre m n μ
    = epsilon m (n + 1) * legendre m (n + 1) μ + epsilon m n * legendre m (n - 1) μ := by
  rcases lt_or_ge n m with h | h
  · rw [epsilon_succ_mul_of_lt h, legendre_of_lt h, legendre_of_lt (by omega)]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have r := congrArg (eval μ) (X_mul_legendrePoly (m := m) k)
  simp only [eval_mul, eval_X, eval_add, eval_C] at r
  rw [epsilon_mul_pred, add_assoc, legendre_add, legendre_add, ← shiftedEpsilon]
  linear_combination legendreScale m * √(1 - μ ^ 2) ^ m * r

/-- **The derivative.** `SPNSDE` uses it for derivatives in the north-south direction. -/
theorem hasDerivAt_legendre (m n : ℕ) {μ : ℝ} (hμ : μ ^ 2 < 1) :
    HasDerivAt (legendre m n) (((n + 1) * epsilon m n * legendre m (n - 1) μ
      - n * epsilon m (n + 1) * legendre m (n + 1) μ) / (1 - μ ^ 2)) μ := by
  rcases lt_or_ge n m with h | h
  · rw [funext (legendre_of_lt h), legendre_of_lt (show n - 1 < m by omega), mul_assoc (n : ℝ),
      epsilon_succ_mul_of_lt h]
    simpa using hasDerivAt_const μ (0 : ℝ)
  have h₀ : 0 < 1 - μ ^ 2 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have d := congrArg (eval μ) (derivative_legendrePoly (m := m) k)
  have r := congrArg (eval μ) (X_mul_legendrePoly (m := m) k)
  have s : HasDerivAt (fun μ : ℝ => √(1 - μ ^ 2)) (-μ / √(1 - μ ^ 2)) μ := by
    have := ((hasDerivAt_pow 2 μ).const_sub 1).sqrt h₀.ne'
    refine this.congr_deriv ?_
    have := (Real.sqrt_pos.2 h₀).ne'
    field_simp
    norm_num
  have := ((s.fun_pow m).const_mul (legendreScale m)).fun_mul ((legendrePoly m k).hasDerivAt μ)
  refine (this.congr_of_eventuallyEq (.of_forall fun μ => legendre_add m k μ)).congr_deriv ?_
  rw [eq_div_iff h₀.ne', mul_assoc _ (epsilon m (m + k)), epsilon_mul_pred, add_assoc, legendre_add,
    ← shiftedEpsilon]
  simp only [eval_mul, eval_C, eval_sub, eval_add, eval_one, eval_pow, eval_X] at d r
  have hs := Real.sq_sqrt h₀.le
  have hs' := (Real.sqrt_pos.2 h₀).ne'
  generalize √(1 - μ ^ 2) = t at hs hs' ⊢
  have hm : (m : ℝ) * t ^ (m - 1) * (-μ / t) * (1 - μ ^ 2) = -(m * t ^ m * μ) := by
    rw [← hs]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      field_simp
      ring
  push_cast
  linear_combination legendreScale m * (legendrePoly m k).eval μ * hm + legendreScale m * t ^ m * d
    - m * legendreScale m * t ^ m * r

end Bjerknes.Spectral

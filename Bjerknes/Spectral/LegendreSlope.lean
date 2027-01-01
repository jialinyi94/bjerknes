module

public import Bjerknes.Spectral.GaussianLatitudes
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Sums of derivatives of Legendre functions on the grid

The wind is made of Legendre functions and their derivatives, divided by the cosine of latitude. Two combinations of
products of these terms are, up to a multiple of the product of the functions themselves, derivatives of polynomials
that vanish at the poles. So their sums on the grid are known.

* `legendrePoly_ode`: the differential equation of the Legendre functions, here for their polynomial factor.
* `sum_legendreSlope_mul_add`: **on the grid the gradients of two spherical harmonics have the product that the
  Laplace operator gives**, `n (n + 1)` if they are the same and zero otherwise.
* `sum_legendreSlope_add`: the product of a gradient with a rotated gradient sums to zero.

These are the discrete forms of two classical integrals.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial Finset

variable {m : ℕ}

theorem shiftedEpsilon_sq (m k : ℕ) : shiftedEpsilon m (k + 1) ^ 2
    = (k + 1) * (2 * m + k + 1) / ((2 * m + 2 * k + 1) * (2 * m + 2 * k + 3)) := by
  rw [shiftedEpsilon, epsilon_sq (by omega) (by omega)]
  congr 1 <;> push_cast <;> ring

/-- The derivative of the next polynomial. -/
theorem derivative_legendrePoly_succ (k : ℕ) :
    C ((2 * m + 2 * k + 1) * shiftedEpsilon m (k + 1)) * derivative (legendrePoly m (k + 1))
      = C (k + 1 : ℝ) * (X * derivative (legendrePoly m k) + C (2 * m + k + 1 : ℝ) * legendrePoly m k) := by
  have h0 : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  refine mul_left_cancel₀ h0 ?_
  have a := derivative_legendrePoly_aux (m := m) k
  have b := derivative_legendrePoly (m := m) (k + 1)
  have r := X_mul_legendrePoly (m := m) (k + 1)
  have s : (2 * m + 2 * k + 1) * (2 * m + 2 * k + 3) * shiftedEpsilon m (k + 1) ^ 2 = (k + 1) * (2 * m + k + 1) := by
    rw [shiftedEpsilon_sq]
    field_simp
  replace s := congrArg (C : ℝ → ℝ[X]) s
  simp only [Nat.add_sub_cancel] at b r
  push_cast at a b ⊢
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at a b r s ⊢
  linear_combination (2 * C (m : ℝ) + 2 * C (k : ℝ) + 1) * C (shiftedEpsilon m (k + 1)) * b
    - (C (k : ℝ) + 1) * X * a + legendrePoly m k * s
    + (2 * C (m : ℝ) + 2 * C (k : ℝ) + 1) * C (shiftedEpsilon m (k + 1)) * (C (k : ℝ) + 1) * r

/-- **The differential equation** of the polynomial factor. -/
theorem legendrePoly_ode (k : ℕ) : (1 - X ^ 2) * derivative (derivative (legendrePoly m k))
    = C (2 * m + 2 : ℝ) * (X * derivative (legendrePoly m k)) - C (k * (2 * m + k + 1) : ℝ) * legendrePoly m k := by
  have a := congrArg derivative (derivative_legendrePoly_aux (m := m) k)
  have b := derivative_legendrePoly_succ (m := m) k
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_X, derivative_C, zero_mul,
    zero_add, one_mul] at a
  norm_num at a
  simp only [map_add, map_mul, map_ofNat, map_one, map_natCast] at a b ⊢
  linear_combination a - b

/-- The polynomial factor of `legendreSlope`. -/
noncomputable def slopePoly (m k : ℕ) : ℝ[X] :=
  (1 - X ^ 2) * derivative (legendrePoly m k) - C (m : ℝ) * (X * legendrePoly m k)

/-- `1 - μ ^ 2` times the derivative of a Legendre function, as `SPNSDE`, `VDTUV` and `UVTVD` compute it. -/
noncomputable def legendreSlope (m n : ℕ) (μ : ℝ) : ℝ :=
  (n + 1) * epsilon m n * legendre m (n - 1) μ - n * epsilon m (n + 1) * legendre m (n + 1) μ

theorem legendreSlope_add (m k : ℕ) {μ : ℝ} :
    legendreSlope m (m + k) μ = legendreScale m * √(1 - μ ^ 2) ^ m * (slopePoly m k).eval μ := by
  have d := congrArg (eval μ) (derivative_legendrePoly (m := m) k)
  have r := congrArg (eval μ) (X_mul_legendrePoly (m := m) k)
  rw [legendreSlope, mul_assoc _ (epsilon m (m + k)), epsilon_mul_pred, add_assoc, legendre_add, ← shiftedEpsilon]
  simp only [slopePoly, eval_mul, eval_C, eval_sub, eval_add, eval_one, eval_pow, eval_X] at d r ⊢
  push_cast
  linear_combination legendreScale m * √(1 - μ ^ 2) ^ m * (m * r - d)

private theorem one_sub_sq_mul_derivative (f : ℝ[X]) : (1 - X ^ 2) * derivative ((1 - X ^ 2) ^ m * f)
    = (1 - X ^ 2) ^ m * ((1 - X ^ 2) * derivative f - C (2 * m : ℝ) * (X * f)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_one, derivative_X, Nat.add_sub_cancel,
      map_mul, map_natCast, map_ofNat]
    push_cast
    ring

private theorem slope_slope (b : ℕ) : (1 - X ^ 2) * derivative (slopePoly m b) - C (m : ℝ) * (X * slopePoly m b)
    = C ((m : ℝ) ^ 2) * legendrePoly m b
      - C (((m + b : ℕ) : ℝ) * ((m + b : ℕ) + 1)) * ((1 - X ^ 2) * legendrePoly m b) := by
  have h := legendrePoly_ode (m := m) b
  simp only [slopePoly, derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_X, derivative_C,
    zero_mul, zero_add, one_mul, zero_sub]
  norm_num
  simp only [map_add, map_mul, map_ofNat, map_one, map_natCast] at h
  have h2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
  linear_combination (1 - X ^ 2) * h - X * (1 - X ^ 2) * derivative (legendrePoly m b) * h2

private theorem natDegree_slopePoly_le (k : ℕ) : (slopePoly m k).natDegree ≤ k + 1 := by
  have hd := natDegree_legendrePoly_le (m := m) k
  have h₁ : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eq_C_of_natDegree_le_zero hd]; simp
    · refine (natDegree_mul_le_of_le h₁ ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd 1))).trans ?_
      omega
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le natDegree_X_le hd).trans ?_)
    omega

variable {N : ℕ}

/-- The sum on the grid of the derivative of a polynomial that vanishes at the poles is zero. -/
private theorem sum_derivative {f : ℝ[X]} (hd : f.natDegree ≤ 2 * N) (hN : 0 < N) (h₁ : f.eval 1 = 0)
    (h₂ : f.eval (-1) = 0) : ∑ j, latitudeWeight N j * (derivative f).eval (latitude N j) = 0 := by
  rw [sum_latitudeWeight_eval]
  · change halfIntegral _ = 0
    rw [halfIntegral_derivative, h₁, h₂]
    simp
  · refine degree_le_natDegree.trans_lt ?_
    have := natDegree_derivative_le f
    exact_mod_cast (by omega : (derivative f).natDegree < 2 * N)

private theorem scale_sq {μ : ℝ} (h : 0 < 1 - μ ^ 2) : (√(1 - μ ^ 2) ^ m) ^ 2 = (1 - μ ^ 2) ^ m := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h.le]

/-- **Gradient times rotated gradient.** -/
theorem sum_legendreSlope_add {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) (h : a + b < 2 * N) :
    (m : ℝ) * ∑ j, latitudeWeight N j * ((legendreSlope m a (latitude N j) * legendre m b (latitude N j)
      + legendre m a (latitude N j) * legendreSlope m b (latitude N j)) / (1 - latitude N j ^ 2)) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h₁ : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  set f : ℝ[X] := (1 - X ^ 2) ^ m * (legendrePoly m a * legendrePoly m b) with hf
  have key := sum_derivative (N := N) (f := f)
    ((natDegree_mul_le_of_le (natDegree_pow_le_of_le m h₁) (natDegree_mul_le_of_le (natDegree_legendrePoly_le a) (natDegree_legendrePoly_le b))).trans (by omega))
    (by omega) (by simp [hf, hm.ne']) (by simp [hf, hm.ne'])
  have row (j : Fin N) : latitudeWeight N j * ((legendreSlope m (m + a) (latitude N j) * legendre m (m + b) (latitude N j)
      + legendre m (m + a) (latitude N j) * legendreSlope m (m + b) (latitude N j)) / (1 - latitude N j ^ 2))
      = legendreScale m ^ 2 * (latitudeWeight N j * (derivative f).eval (latitude N j)) := by
    have hj := one_sub_latitude_sq_pos j
    have e := congrArg (eval (latitude N j)) (one_sub_sq_mul_derivative (m := m) (legendrePoly m a * legendrePoly m b))
    have s := scale_sq (m := m) hj
    rw [mul_left_comm (legendreScale m ^ 2)]
    congr 1
    rw [div_eq_iff hj.ne', legendreSlope_add, legendreSlope_add, legendre_add, legendre_add]
    simp only [← hf, slopePoly, derivative_mul, eval_mul, eval_sub, eval_add, eval_one, eval_pow, eval_X, eval_C] at e ⊢
    rw [← s] at e
    linear_combination -legendreScale m ^ 2 * e
  rw [sum_congr rfl fun j _ => row j, ← mul_sum, key, mul_zero, mul_zero]

/-- **Gradient times gradient.** -/
theorem sum_legendreSlope_mul_add {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) (h : a + b < 2 * N) :
    ∑ j, latitudeWeight N j * ((m ^ 2 * (legendre m a (latitude N j) * legendre m b (latitude N j))
      + legendreSlope m a (latitude N j) * legendreSlope m b (latitude N j)) / (1 - latitude N j ^ 2))
      = if a = b then (b * (b + 1) : ℝ) else 0 := by
  have orth := sum_legendre_mul ha hb h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h₁ : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  set f : ℝ[X] := (1 - X ^ 2) ^ m * (legendrePoly m a * slopePoly m b) with hf
  have h0 (x : ℝ) (hx : x ^ 2 = 1) : f.eval x = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hf, slopePoly, hx]
    · simp [hf, hx, hm.ne']
  have key := sum_derivative (N := N) (f := f)
    ((natDegree_mul_le_of_le (natDegree_pow_le_of_le m h₁)
      (natDegree_mul_le_of_le (natDegree_legendrePoly_le a) (natDegree_slopePoly_le b))).trans (by omega))
    (by omega) (h0 1 (by norm_num)) (h0 (-1) (by norm_num))
  have row (j : Fin N) : (m ^ 2 * (legendre m (m + a) (latitude N j) * legendre m (m + b) (latitude N j))
      + legendreSlope m (m + a) (latitude N j) * legendreSlope m (m + b) (latitude N j)) / (1 - latitude N j ^ 2)
      = legendreScale m ^ 2 * (derivative f).eval (latitude N j) + ((m + b : ℕ) * ((m + b : ℕ) + 1) : ℝ)
        * (legendre m (m + a) (latitude N j) * legendre m (m + b) (latitude N j)) := by
    have hj := one_sub_latitude_sq_pos j
    have e := congrArg (eval (latitude N j)) (one_sub_sq_mul_derivative (m := m) (legendrePoly m a * slopePoly m b))
    have e' := congrArg (eval (latitude N j)) (slope_slope (m := m) b)
    have s := scale_sq (m := m) hj
    rw [div_eq_iff hj.ne', legendreSlope_add, legendreSlope_add, legendre_add, legendre_add]
    have hs : (slopePoly m a).eval (latitude N j) = (1 - latitude N j ^ 2)
        * (derivative (legendrePoly m a)).eval (latitude N j) - m * (latitude N j * (legendrePoly m a).eval (latitude N j)) := by
      simp [slopePoly]
    rw [hs]
    simp only [← hf, derivative_mul, eval_mul, eval_sub, eval_add, eval_one, eval_pow, eval_X, eval_C] at e e' ⊢
    rw [← s] at e
    linear_combination -legendreScale m ^ 2 * e
      - legendreScale m ^ 2 * (√(1 - latitude N j ^ 2) ^ m) ^ 2 * (legendrePoly m a).eval (latitude N j) * e'
  have row' (j : Fin N) := (congrArg (latitudeWeight N j * ·) (row j)).trans (show _ =
    legendreScale m ^ 2 * (latitudeWeight N j * (derivative f).eval (latitude N j))
      + ((m + b : ℕ) * ((m + b : ℕ) + 1) : ℝ) * (latitudeWeight N j
        * (legendre m (m + a) (latitude N j) * legendre m (m + b) (latitude N j))) by ring)
  rw [sum_congr rfl fun j _ => row' j, sum_add_distrib, ← mul_sum, ← mul_sum, key, orth]
  simp

end Bjerknes.Spectral

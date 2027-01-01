module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials from a symmetric three-term recurrence

For numbers `e 1, e 2, ...` let `p 0 = 1` and `X p n = e (n+1) p (n+1) + e n p (n-1)`. These polynomials
are orthonormal for every linear functional `L` with `L 1 = 1` and `L (p n) = 0` for `n > 0`
(`functional_mul`). So for a family that is given by its recurrence only one integral per polynomial is
needed.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial

/-- The polynomials with `p 0 = 1` and `X p n = e (n+1) p (n+1) + e n p (n-1)`. -/
noncomputable def recPoly (e : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (e 1)⁻¹ * X
  | n + 2 => C (e (n + 2))⁻¹ * (X * recPoly e (n + 1) - C (e (n + 1)) * recPoly e n)

variable {e : ℕ → ℝ}

theorem X_mul_recPoly (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (n : ℕ) :
    X * recPoly e n = C (e (n + 1)) * recPoly e (n + 1) + C (e n) * recPoly e (n - 1) := by
  have c {n : ℕ} (hn : 0 < n) : C (e n) * C (e n)⁻¹ = (1 : ℝ[X]) := by
    rw [← C_mul, mul_inv_cancel₀ (he n hn), C_1]
  cases n with
  | zero =>
    simp only [recPoly, h₀, C_0]
    linear_combination -X * c (n := 1) one_pos
  | succ n =>
    simp only [recPoly, Nat.add_sub_cancel]
    linear_combination -(X * recPoly e (n + 1) - C (e (n + 1)) * recPoly e n) * c (n := n + 2) (by omega)

theorem degree_recPoly (he : ∀ n, 0 < n → e n ≠ 0) (n : ℕ) : (recPoly e n).degree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [recPoly]
    | 1 => rw [recPoly, degree_C_mul (inv_ne_zero (he 1 one_pos)), degree_X]; rfl
    | n + 2 =>
      rw [recPoly, degree_C_mul (inv_ne_zero (he _ (by omega)))]
      have h₁ : (X * recPoly e (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, ih (n + 1) (by omega)]; norm_cast; omega
      rw [degree_sub_eq_left_of_degree_lt, h₁]
      rw [h₁]
      rw [degree_C_mul (he _ (by omega)), ih n (by omega)]
      exact_mod_cast (by omega : n < n + 2)

/-- The polynomials are even for even `n` and odd for odd `n`. -/
theorem eval_neg_recPoly (e : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (recPoly e n).eval (-x) = (-1) ^ n * (recPoly e n).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [recPoly]
    | 1 => simp [recPoly]
    | n + 2 =>
      simp only [recPoly, eval_mul, eval_sub, eval_C, eval_X, ih n (by omega), ih (n + 1) (by omega)]
      ring

/-- **The polynomials are orthonormal** for a functional that is zero on all of them but the first. -/
theorem functional_mul (h₀ : e 0 = 0) (he : ∀ n, 0 < n → e n ≠ 0) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hL : ∀ n, 0 < n → L (recPoly e n) = 0) (a b : ℕ) :
    L (recPoly e a * recPoly e b) = if a = b then 1 else 0 := by
  have hr := X_mul_recPoly h₀ he
  have step (a b : ℕ) : e (a + 1) * L (recPoly e (a + 1) * recPoly e b) + e a * L (recPoly e (a - 1) * recPoly e b)
      = e (b + 1) * L (recPoly e a * recPoly e (b + 1)) + e b * L (recPoly e a * recPoly e (b - 1)) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    simp only [smul_eq_C_mul]
    linear_combination recPoly e a * hr b - recPoly e b * hr a
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    match a with
    | 0 =>
      rw [recPoly, one_mul]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa [recPoly] using h1
      · rw [hL b hb, ite_eq_right (by omega)]
    | a + 1 =>
      have h := step a b
      rw [ih a (by omega), ih a (by omega)] at h
      have h' : e a * L (recPoly e (a - 1) * recPoly e b) = if a = b + 1 then e a else 0 := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp [h₀]
        · rw [ih (a - 1) (by omega)]
          simp only [show a - 1 = b ↔ a = b + 1 by omega, mul_ite, mul_one, mul_zero]
      have h'' : e b * (if a = b - 1 then 1 else 0) = if a + 1 = b then e (a + 1) else 0 := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp [h₀]
        · simp only [show a = b - 1 ↔ a + 1 = b by omega]
          split_ifs with hab
          · rw [hab, mul_one]
          · rw [mul_zero]
      have h3 : e (b + 1) * (if a = b + 1 then 1 else 0) = if a = b + 1 then e a else 0 := by
        split_ifs with hab
        · rw [hab, mul_one]
        · rw [mul_zero]
      refine mul_left_cancel₀ (he (a + 1) (by omega)) ?_
      rw [h', h'', h3] at h
      rw [mul_ite, mul_one, mul_zero]
      linarith

end Bjerknes.Spectral

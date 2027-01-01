module

public import Bjerknes.Spectral.CosineSeries
import Bjerknes.Spectral.LegendreSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The recurrence of Belousov

By default, up to truncation 1280, OpenIFS computes the Legendre functions with `SUPOL`, one latitude at a time and for
all orders together. (`contrib/ectrans/src/trans/internal/`, CY48R1.1; the coefficients are set in `INI_POL`.) In exact
arithmetic each of its formulas gives `legendre m n μ`:

* `m = 0`: the cosine series, `cosineValue_eq`.
* `m = 1`, `legendre_one_eq_cosine`: the derivative of that series.
* `m = n`, `legendre_diagonal`: from the previous function of this kind.
* `2 ≤ m < n`, `legendre_belousov`: **the recurrence of Belousov**, from order `m - 2` and from `n - 1`.

The proof of the last one uses that the derivative of the polynomial factor for order `m` is a multiple of the factor for
order `m + 1`. So order `m` comes from the second derivative of the factor for order `m - 2`, and the differential
equation does the rest.

Not included: very near a pole the program sets the cosine of latitude to zero and `μ = 1`, also at the south pole, where
the functions with `2 ≤ m < n` then come out wrong. Without a stretched grid `SULEG` calls it only for the north. It also
replaces a function with `m = n` by zero if it is near the smallest number that the computer can store.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Polynomial Finset

variable {m : ℕ}

private theorem C_shiftedEpsilon_sq (m k : ℕ) : (2 * C (m : ℝ) + 2 * C (k : ℝ) + 1) * (2 * C (m : ℝ) + 2 * C (k : ℝ) + 3)
    * C (shiftedEpsilon m (k + 1)) ^ 2 = (C (k : ℝ) + 1) * (2 * C (m : ℝ) + C (k : ℝ) + 1) := by
  have s : (2 * m + 2 * k + 1) * (2 * m + 2 * k + 3) * shiftedEpsilon m (k + 1) ^ 2 = (k + 1) * (2 * m + k + 1) := by
    rw [shiftedEpsilon_sq]; field_simp
  replace s := congrArg (C : ℝ → ℝ[X]) s
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at s
  exact s

/-- The derivatives satisfy the recurrence of the next order, up to factors. -/
private theorem X_mul_derivative (k : ℕ) :
    C (((k + 2) * (2 * m + k + 1) : ℝ)) * (X * derivative (legendrePoly m (k + 1)))
      = C (((k + 1) * (2 * m + k + 1) * shiftedEpsilon m (k + 2) : ℝ)) * derivative (legendrePoly m (k + 2))
        + C (((k + 2) * (2 * m + k + 2) * shiftedEpsilon m (k + 1) : ℝ)) * derivative (legendrePoly m k) := by
  have a := derivative_legendrePoly_succ (m := m) (k + 1)
  have r := congrArg derivative (X_mul_legendrePoly (m := m) (k + 1))
  simp only [derivative_mul, derivative_X, derivative_add, derivative_C, zero_mul, zero_add, one_mul,
    Nat.add_sub_cancel] at r
  push_cast at a
  simp only [map_add, map_mul, map_ofNat, map_one] at a ⊢
  linear_combination (C (k : ℝ) + 2) * (2 * C (m : ℝ) + C (k : ℝ) + 2) * r + a

/-- The factor between the derivative for order `m` and the function of order `m + 1`. -/
private noncomputable def raise (m k : ℕ) : ℝ := √((k + 1) * (2 * m + k + 2)) * √((2 * m + 3) / (2 * m + 2))

private theorem raise_pos (m k : ℕ) : 0 < raise m k := by rw [raise]; positivity

private theorem raise_sq (m k : ℕ) : raise m k ^ 2 = (k + 1) * (2 * m + k + 2) * ((2 * m + 3) / (2 * m + 2)) := by
  rw [raise, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private theorem shiftedEpsilon_nonneg (m k : ℕ) : 0 ≤ shiftedEpsilon m k := Real.sqrt_nonneg _

private theorem raise_mul (m k : ℕ) :
    (k + 2) * (raise m k * shiftedEpsilon (m + 1) (k + 1)) = (k + 1) * (shiftedEpsilon m (k + 2) * raise m (k + 1))
    ∧ (2 * m + k + 2) * (raise m (k + 1) * shiftedEpsilon (m + 1) (k + 1))
      = (2 * m + k + 3) * (shiftedEpsilon m (k + 2) * raise m k) := by
  have h₁ := (raise_pos m k).le
  have h₂ := (raise_pos m (k + 1)).le
  have h₃ := shiftedEpsilon_nonneg (m + 1) (k + 1)
  have h₄ := shiftedEpsilon_nonneg m (k + 2)
  constructor
  all_goals
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, raise_sq, raise_sq, shiftedEpsilon_sq, shiftedEpsilon_sq]
    push_cast
    rw [show (2 * ((m : ℝ) + 1) + 2 * k + 1) = 2 * m + 2 * k + 3 by ring,
      show (2 * ((m : ℝ) + 1) + 2 * k + 3) = 2 * m + 2 * k + 5 by ring,
      show (2 * (m : ℝ) + 2 * (k + 1) + 1) = 2 * m + 2 * k + 3 by ring,
      show (2 * (m : ℝ) + 2 * (k + 1) + 3) = 2 * m + 2 * k + 5 by ring]
    field_simp
    ring

/-- **The derivative raises the order.** -/
private theorem derivative_eq_raise (k : ℕ) :
    derivative (legendrePoly m (k + 1)) = C (raise m k) * legendrePoly (m + 1) k := by
  have p0 (m : ℕ) : legendrePoly m 0 = 1 := rfl
  have hε := shiftedEpsilon_ne_zero (m := m)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have h := congrArg derivative (X_mul_legendrePoly (m := m) 0)
      rw [p0, shiftedEpsilon_zero] at h
      rw [C_0, zero_mul, add_zero, mul_one, derivative_X, derivative_C_mul] at h
      have e : shiftedEpsilon m 1 * raise m 0 = 1 := by
        have h₁ := (raise_pos m 0).le
        have h₂ := shiftedEpsilon_nonneg m 1
        refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
        rw [mul_pow, raise_sq, shiftedEpsilon_sq]
        push_cast
        field_simp
        ring
      refine mul_left_cancel₀ (C_ne_zero.2 (hε 1 one_pos)) ?_
      rw [← mul_assoc, ← C_mul, e, p0, ← h]
      simp
    | k + 1 =>
      have h := X_mul_derivative (m := m) k
      have q := X_mul_legendrePoly (m := m + 1) k
      have n₁ := congrArg (C : ℝ → ℝ[X]) (raise_mul m k).1
      have h₀ : C (shiftedEpsilon (m + 1) k * raise m k * ((k + 2) * (2 * m + k + 1)) : ℝ) * legendrePoly (m + 1) (k - 1)
          = C ((k + 2) * (2 * m + k + 2) * shiftedEpsilon m (k + 1) : ℝ) * derivative (legendrePoly m k) := by
        cases k with
        | zero => rw [shiftedEpsilon_zero, p0, p0, derivative_one]; simp
        | succ k =>
          rw [ih k (by omega), ← mul_assoc (C _) (C (raise m k)), ← C_mul, Nat.add_sub_cancel]
          congr 2
          have := (raise_mul m k).2
          push_cast
          linear_combination (k + 3 : ℝ) * this
      refine mul_left_cancel₀ (C_ne_zero.2 (show (k + 1) * (2 * m + k + 1) * shiftedEpsilon m (k + 2) ≠ 0 from
        mul_ne_zero (by positivity) (hε _ (by omega)))) ?_
      rw [ih k (by omega)] at h
      simp only [map_add, map_mul, map_ofNat, map_one] at h n₁ h₀ ⊢
      linear_combination -h + (C (k : ℝ) + 2) * (2 * C (m : ℝ) + C (k : ℝ) + 1) * C (raise m k) * q + h₀
        + (2 * C (m : ℝ) + C (k : ℝ) + 1) * legendrePoly (m + 1) (k + 1) * n₁

private theorem belousov_aux (k : ℕ) :
    C (2 * m + k + 2 : ℝ) * ((1 - X ^ 2) * derivative (derivative (legendrePoly m (k + 2))))
      = C ((2 * m + k + 3) * (2 * m + 2 * k + 5) * (2 * m + 2 * k + 3) * shiftedEpsilon m (k + 2)
          * shiftedEpsilon m (k + 1)) * legendrePoly m k
        - C ((2 * m + k + 3) * (k + 1) * (2 * m + 2 * k + 5) * shiftedEpsilon m (k + 2)) * (X * legendrePoly m (k + 1))
        + C ((2 * m + 2 * k + 5) * shiftedEpsilon m (k + 2))
          * (X * ((1 - X ^ 2) * derivative (derivative (legendrePoly m (k + 1))))) := by
  have h0 : C ((2 * m + 2 * k + 3) * shiftedEpsilon m (k + 2)) ≠ (0 : ℝ[X]) :=
    C_ne_zero.2 (mul_ne_zero (by positivity) (shiftedEpsilon_ne_zero _ (by omega)))
  refine mul_left_cancel₀ h0 ?_
  have a := derivative_legendrePoly_succ (m := m) (k + 1)
  have r := X_mul_legendrePoly (m := m) (k + 1)
  have s := C_shiftedEpsilon_sq m (k + 1)
  have o₁ := legendrePoly_ode (m := m) (k + 1)
  have o₂ := legendrePoly_ode (m := m) (k + 2)
  simp only [Nat.add_sub_cancel] at r
  rw [o₁, o₂]
  push_cast at a s ⊢
  simp only [map_add, map_mul, map_ofNat, map_one] at a r s ⊢
  set M : ℝ[X] := C (m : ℝ)
  set K : ℝ[X] := C (k : ℝ)
  linear_combination (2 * M + K + 2) * (2 * M + 2) * X * a
    + (2 * M + K + 2) * (2 * M + 2 * K + 3) * (K + 2) * (2 * M + K + 3) * r
    + ((2 * M + K + 3) * (K + 1) * (X * legendrePoly m (k + 1)) - (2 * M + K + 3) * (2 * M + 2 * K + 3)
        * C (shiftedEpsilon m (k + 1)) * legendrePoly m k - X * ((2 * M + 2) * (X * derivative (legendrePoly m (k + 1)))
        - (K + 1) * (2 * M + (K + 1) + 1) * legendrePoly m (k + 1))) * s

/-! ### The formulas of `SUPOL` -/

/-- `DDC` of `INI_POL`. -/
noncomputable def belousovC (m n : ℕ) : ℝ :=
  √((2 * n + 1) * (n + m - 1) * (n + m - 3) / ((2 * n - 3) * (n + m) * (n + m - 2)))

/-- `DDD` of `INI_POL`. -/
noncomputable def belousovD (m n : ℕ) : ℝ :=
  √((2 * n + 1) * (n + m - 1) * (n - m + 1) / ((2 * n - 1) * (n + m) * (n + m - 2)))

/-- `DDE` of `INI_POL`. -/
noncomputable def belousovE (m n : ℕ) : ℝ := √((2 * n + 1) * (n - m) / ((2 * n - 1) * (n + m)))

private noncomputable def raiseTwo (m k : ℕ) : ℝ := √((k + 1) * (k + 2) * (2 * m + k + 3) * (2 * m + k + 4))

private theorem raiseTwo_pos (m k : ℕ) : 0 < raiseTwo m k := by rw [raiseTwo]; positivity

private theorem raiseTwo_sq (m k : ℕ) : raiseTwo m k ^ 2 = (k + 1) * (k + 2) * (2 * m + k + 3) * (2 * m + k + 4) :=
  Real.sq_sqrt (by positivity)

private theorem scale_mul_raise (m k : ℕ) :
    legendreScale m * (raise m (k + 1) * raise (m + 1) k) = raiseTwo m k * legendreScale (m + 2) := by
  have h : raise m (k + 1) * raise (m + 1) k
      = raiseTwo m k * (√((2 * m + 3) / (2 * m + 2)) * √((2 * (m + 1 : ℕ) + 3) / (2 * (m + 1 : ℕ) + 2))) := by
    have h₁ := (raise_pos m (k + 1)).le
    have h₂ := (raise_pos (m + 1) k).le
    have h₃ := (raiseTwo_pos m k).le
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, raise_sq, raise_sq, raiseTwo_sq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [h, legendreScale, legendreScale, prod_range_succ, prod_range_succ]
  ring

/-- The function of order `m + 2` from the second derivative for order `m`. -/
private theorem raiseTwo_mul_legendre {μ : ℝ} (hμ : μ ^ 2 ≤ 1) (m k : ℕ) :
    raiseTwo m k * legendre (m + 2) (m + 2 + k) μ = legendreScale m * √(1 - μ ^ 2) ^ m
      * ((1 - μ ^ 2) * (derivative (derivative (legendrePoly m (k + 2)))).eval μ) := by
  have hs := Real.sq_sqrt (sub_nonneg.2 hμ)
  rw [derivative_eq_raise, derivative_C_mul, derivative_eq_raise, legendre_add, eval_mul, eval_mul, eval_C, eval_C,
    pow_add, hs]
  linear_combination -(√(1 - μ ^ 2) ^ m * (1 - μ ^ 2) * (legendrePoly (m + 2) k).eval μ) * scale_mul_raise m k

private theorem coefficients (m k : ℕ) :
    (2 * m + k + 3) * raiseTwo m (k + 1) * belousovC (m + 2) (m + 2 + (k + 1))
      = (2 * m + k + 4) * (2 * m + 2 * k + 7) * (2 * m + 2 * k + 5) * shiftedEpsilon m (k + 3)
        * shiftedEpsilon m (k + 2)
    ∧ (2 * m + k + 3) * raiseTwo m (k + 1) * belousovD (m + 2) (m + 2 + (k + 1))
      = (2 * m + k + 4) * (k + 2) * (2 * m + 2 * k + 7) * shiftedEpsilon m (k + 3)
    ∧ (2 * m + k + 3) * raiseTwo m (k + 1) * belousovE (m + 2) (m + 2 + (k + 1))
      = (2 * m + 2 * k + 7) * shiftedEpsilon m (k + 3) * raiseTwo m k := by
  have h₁ := (raiseTwo_pos m (k + 1)).le
  have h₂ := shiftedEpsilon_nonneg m (k + 3)
  have h₃ := shiftedEpsilon_nonneg m (k + 2)
  have h₄ := (raiseTwo_pos m k).le
  have c : belousovC (m + 2) (m + 2 + (k + 1)) = √((2 * m + 2 * k + 7) * (2 * m + k + 4) * (2 * m + k + 2)
      / ((2 * m + 2 * k + 3) * (2 * m + k + 5) * (2 * m + k + 3))) := by
    rw [belousovC]; push_cast; congr 2 <;> ring
  have d : belousovD (m + 2) (m + 2 + (k + 1)) = √((2 * m + 2 * k + 7) * (2 * m + k + 4) * (k + 2)
      / ((2 * m + 2 * k + 5) * (2 * m + k + 5) * (2 * m + k + 3))) := by
    rw [belousovD]; push_cast; congr 2 <;> ring
  have e : belousovE (m + 2) (m + 2 + (k + 1)) = √((2 * m + 2 * k + 7) * (k + 1)
      / ((2 * m + 2 * k + 5) * (2 * m + k + 5))) := by
    rw [belousovE]; push_cast; congr 2 <;> ring
  rw [c, d, e]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    simp only [raiseTwo_sq, shiftedEpsilon_sq]
    push_cast
    simp only [show (2 * (m : ℝ) + 2 * (k + 2) + 1) = 2 * m + 2 * k + 5 by ring,
      show (2 * (m : ℝ) + 2 * (k + 2) + 3) = 2 * m + 2 * k + 7 by ring,
      show (2 * (m : ℝ) + 2 * (k + 1) + 1) = 2 * m + 2 * k + 3 by ring,
      show (2 * (m : ℝ) + 2 * (k + 1) + 3) = 2 * m + 2 * k + 5 by ring]
    field_simp
    ring

/-- **The recurrence of Belousov**, with which `SUPOL` computes the functions for `2 ≤ m < n`. -/
theorem legendre_belousov {m n : ℕ} (hm : 2 ≤ m) (h : m < n) {μ : ℝ} (hμ : μ ^ 2 ≤ 1) : legendre m n μ
    = belousovC m n * legendre (m - 2) (n - 2) μ - belousovD m n * legendre (m - 2) (n - 1) μ * μ
      + belousovE m n * legendre m (n - 1) μ * μ := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 + (k + 1) := ⟨n - m - 3, by omega⟩
  have a := congrArg (eval μ) (belousov_aux (m := m) (k + 1))
  have r₁ := raiseTwo_mul_legendre hμ m (k + 1)
  have r₂ := raiseTwo_mul_legendre hμ m k
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_pow] at a
  push_cast at a
  refine mul_left_cancel₀ (show (2 * m + k + 3) * raiseTwo m (k + 1) ≠ 0 from
    mul_ne_zero (by positivity) (raiseTwo_pos _ _).ne') ?_
  rw [show m + 2 - 2 = m by omega, show m + 2 + (k + 1) - 2 = m + (k + 1) by omega,
    show m + 2 + (k + 1) - 1 = m + (k + 2) by omega, legendre_add m (k + 1), legendre_add m (k + 2),
    show m + (k + 2) = m + 2 + k by omega]
  obtain ⟨c, d, e⟩ := coefficients m k
  set S := legendreScale m * √(1 - μ ^ 2) ^ m
  linear_combination (2 * m + k + 3 : ℝ) * r₁ + S * a - S * (legendrePoly m (k + 1)).eval μ * c
    + S * (legendrePoly m (k + 2)).eval μ * μ * d - legendre (m + 2) (m + 2 + k) μ * μ * e
    - (2 * m + 2 * k + 7) * shiftedEpsilon m (k + 3) * μ * r₂

/-- **Order 1**: `PDDPOL(1, n)` of `SUPOL`, from the cosine series. `θ` is the angle from the north pole. -/
theorem legendre_one_eq_cosine {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    legendre 1 n (Real.cos θ) = -cosineDerivative n θ / √(n * (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  have h0 (x : ℝ) : legendre 0 (1 + k) x = (legendrePoly 0 (k + 1)).eval x := by
    simp [legendre, legendreScale, add_comm]
  have h : HasDerivAt (cosineValue (1 + k)) ((derivative (legendrePoly 0 (k + 1))).eval (Real.cos θ) * -Real.sin θ) θ := by
    refine (((legendrePoly 0 (k + 1)).hasDerivAt _).comp θ (Real.hasDerivAt_cos θ)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    rw [cosineValue_eq, h0]
    rfl
  have hs : √(1 - Real.cos θ ^ 2) = Real.sin θ := by rw [← Real.sin_sq, Real.sqrt_sq hθ]
  rw [(hasDerivAt_cosineValue _ θ).unique h, derivative_eq_raise, legendre_add, hs, eq_div_iff (by positivity), raise,
    eval_mul, eval_C, legendreScale]
  push_cast
  rw [show ((1 : ℝ) + k) * (1 + k + 1) = (k + 1) * (2 * 0 + k + 2) by ring]
  simp
  ring

/-- **The diagonal**: `PDDPOL(n, n)` from `PDDPOL(n - 1, n - 1)`. -/
theorem legendre_diagonal (n : ℕ) (μ : ℝ) : legendre (n + 1) (n + 1) μ
    = legendre n n μ * √(1 - μ ^ 2) * √((2 * (n + 1 : ℕ) + 1) / (2 * (n + 1 : ℕ))) := by
  rw [legendre_zero, legendre_zero, legendreScale, prod_range_succ, ← legendreScale, pow_succ]
  push_cast
  rw [show (2 * ((n : ℝ) + 1) + 1) = 2 * n + 3 by ring, show (2 * ((n : ℝ) + 1)) = 2 * n + 2 by ring]
  ring

end Bjerknes.Spectral

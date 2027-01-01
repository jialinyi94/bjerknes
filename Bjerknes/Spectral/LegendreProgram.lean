module

public import Bjerknes.Spectral.Legendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The three branches of `SUPOLF`

`SUPOLF` (`contrib/ectrans/src/trans/internal/`, CY48R1.1) computes the Legendre functions of one order `m` at
one latitude. It has three branches. In exact arithmetic each gives `legendre m n μ`:

* `m = 0`, `legendre_order_zero`: the classical Legendre polynomials, then the normalisation.
* `m = 1`, `legendre_order_one`: the derivative of these polynomials, away from the poles.
* `m ≥ 2`, `legendre_zero` to `legendre_three` and `legendre_step`: four explicit functions, then steps from `n`
  to `n + 2`. The program divides by `supolfC`, which is not zero (`supolfC_pos`).

Not included: for `m ≥ 2` the program scales small numbers by `1e100` against underflow, and it replaces results
that stay below the machine precision by the machine precision.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset

variable {m : ℕ}

/-- `DCL` of `SUPOLF`. -/
noncomputable def supolfC (m n : ℕ) : ℝ := √(((n - m + 1) * (n - m + 2) * (n + m + 1) * (n + m + 2))
  / ((2 * n + 1) * (2 * n + 3) * (2 * n + 3) * (2 * n + 5)))

/-- `DDL` of `SUPOLF`. -/
noncomputable def supolfD (m n : ℕ) : ℝ :=
  (2 * n * (n + 1) - 2 * m ^ 2 - 1) / ((2 * n - 1) * (2 * n + 3))

theorem supolfC_eq {n : ℕ} (h : m ≤ n) : supolfC m n = epsilon m (n + 1) * epsilon m (n + 2) := by
  have hm : (m : ℝ) ≤ n := by exact_mod_cast h
  have h₀ : (0 : ℝ) ≤ m := by positivity
  rw [epsilon, epsilon, ← Real.sqrt_mul (div_nonneg (by push_cast; nlinarith)
    (four_mul_sq_sub_one_pos (by omega)).le), supolfC, div_mul_div_comm]
  push_cast
  congr 2 <;> ring

theorem supolfC_pos {n : ℕ} (h : m ≤ n) : 0 < supolfC m n := by
  rw [supolfC_eq h]
  exact mul_pos (epsilon_pos (by omega)) (epsilon_pos (by omega))

theorem supolfD_eq {n : ℕ} (h : m ≤ n) : supolfD m n = epsilon m n ^ 2 + epsilon m (n + 1) ^ 2 := by
  have h₁ : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have h₂ : (2 * n + 3 : ℝ) ≠ 0 := by positivity
  have h₃ : (2 * n - 1 : ℝ) ≠ 0 := by
    intro h
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  refine mul_left_cancel₀ h₂ ?_
  have := epsilon_succ_sq h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by omega
    rw [epsilon_self] at *
    norm_num [supolfD] at *
    linarith
  · have e := epsilon_sq h hn
    rw [show (4 * (n : ℝ) ^ 2 - 1) = (2 * n - 1) * (2 * n + 1) by ring] at e
    rw [mul_add, this, e, supolfD]
    field_simp
    ring

private theorem epsilon_add_eq {m j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x)
    (h : x ^ 2 = j * (2 * m + j) / ((2 * (m + j) - 1) * (2 * (m + j) + 1))) : epsilon m (m + j) = x := by
  have h₀ : 0 ≤ epsilon m (m + j) := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h₀ hx).1 ?_
  rw [epsilon_sq (by omega) (by omega), h]
  push_cast
  congr 1 <;> ring

private theorem epsilon_one (m : ℕ) : epsilon m (m + 1) = 1 / √(2 * m + 3) := by
  refine epsilon_add_eq one_pos (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by positivity), show (2 * ((m : ℝ) + (1 : ℕ)) - 1) = 2 * m + 1 by push_cast; ring,
    show (2 * ((m : ℝ) + (1 : ℕ)) + 1) = 2 * m + 3 by push_cast; ring]
  push_cast
  field_simp

private theorem epsilon_two (m : ℕ) :
    epsilon m (m + 2) = √2 * √(2 * m + 2) / (√(2 * m + 3) * √(2 * m + 5)) := by
  refine epsilon_add_eq two_pos (by positivity) ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  congr 1
  ring

private theorem epsilon_three (m : ℕ) :
    epsilon m (m + 3) = √3 * √(2 * m + 3) / (√(2 * m + 5) * √(2 * m + 7)) := by
  refine epsilon_add_eq three_pos (by positivity) ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  congr 1
  ring

/-- The product in `SUPOLF`: `ZFAC * SQRT((2 * KM + 1) / (2 * KM))`. -/
theorem legendreScale_succ (m : ℕ) : legendreScale (m + 1)
    = (∏ j ∈ range m, √(2 * j + 1) / √(2 * j + 2)) * √(2 * m + 1) * √((2 * m + 3) / (2 * m + 2)) := by
  have h (m : ℕ) : legendreScale m = (∏ j ∈ range m, √(2 * j + 1 : ℝ) / √(2 * j + 2)) * √(2 * m + 1) := by
    induction m with
    | zero => simp [legendreScale]
    | succ m ih =>
      rw [legendreScale, prod_range_succ, ← legendreScale, ih, prod_range_succ, Real.sqrt_div (by positivity)]
      push_cast
      rw [show (2 * ((m : ℝ) + 1) + 1) = 2 * m + 3 by ring]
      ring
  rw [← h, legendreScale, prod_range_succ, ← legendreScale]

/-! The first four functions, from which `SUPOLF` starts for `m ≥ 2`. -/

theorem legendre_zero (m : ℕ) (μ : ℝ) : legendre m m μ = legendreScale m * √(1 - μ ^ 2) ^ m := by
  simpa [legendrePoly, recPoly] using legendre_add m 0 μ

theorem legendre_one (m : ℕ) (μ : ℝ) :
    legendre m (m + 1) μ = legendreScale m * √(1 - μ ^ 2) ^ m * (√(2 * m + 3) * μ) := by
  have h := mul_legendre (le_refl m) μ
  have h₃ : 0 < √(2 * m + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [epsilon_self, zero_mul, add_zero, epsilon_one, legendre_zero] at h
  field_simp at h
  linear_combination -h

theorem legendre_two (m : ℕ) (μ : ℝ) : legendre m (m + 2) μ = legendreScale m * √(1 - μ ^ 2) ^ m
    * (√(2 * m + 5) / (√2 * √(2 * m + 2)) * ((2 * m + 3) * μ ^ 2 - 1)) := by
  have h := mul_legendre (m := m) (n := m + 1) (by omega) μ
  have h₂ : 0 < √(2 * m + 2 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h₃ : 0 < √(2 * m + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h₅ : 0 < √(2 * m + 5 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have q₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m + 3 by positivity)
  rw [Nat.add_sub_cancel, add_assoc, epsilon_two, epsilon_one, legendre_zero, legendre_one] at h
  generalize √(2 * m + 3 : ℝ) = a at *
  field_simp at h ⊢
  linear_combination -h + √(2 * m + 5) * legendreScale m * √(1 - μ ^ 2) ^ m * μ ^ 2 * q₃

theorem legendre_three (m : ℕ) (μ : ℝ) : legendre m (m + 3) μ = legendreScale m * √(1 - μ ^ 2) ^ m
    * (√(2 * m + 3) * √(2 * m + 7) / (√2 * √3 * √(2 * m + 2)) * (μ * ((2 * m + 5) * μ ^ 2 - 3))) := by
  have h := mul_legendre (m := m) (n := m + 2) (by omega) μ
  have h₂ : 0 < √(2 * m + 2 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h₃ : 0 < √(2 * m + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h₅ : 0 < √(2 * m + 5 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have h₇ : 0 < √(2 * m + 7 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)
  have q₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m + 2 by positivity)
  have q₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m + 3 by positivity)
  have q₅ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m + 5 by positivity)
  rw [show m + 2 - 1 = m + 1 by omega, add_assoc, epsilon_two, epsilon_three, legendre_two, legendre_one] at h
  generalize √(2 * m + 3 : ℝ) = a at *
  generalize √(2 * m + 5 : ℝ) = b at *
  generalize √(2 * m + 2 : ℝ) = c at *
  generalize legendreScale m * √(1 - μ ^ 2) ^ m = T at *
  field_simp at h ⊢
  refine mul_left_cancel₀ h₃.ne' ?_
  linear_combination -h + μ * T * √(2 * m + 7) * ((μ ^ 2 * (2 * m + 3) - 1) * q₅ - c ^ 2 * q - 2 * q₂
    - (μ ^ 2 * (2 * m + 5) - 3) * q₃)

/-- **The step of `SUPOLF`**, which goes from `n - 2` and `n` to `n + 2`, gives the next function of the same
parity. -/
theorem legendre_step {n : ℕ} (h : m + 2 ≤ n) (μ : ℝ) : legendre m (n + 2) μ
    = ((μ * μ - supolfD m n) * legendre m n μ - supolfC m (n - 2) * legendre m (n - 2) μ) / supolfC m n := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h₀ := mul_legendre (m := m) (n := n + 1) (by omega) μ
  have h₁ := mul_legendre (m := m) (n := n + 2) (by omega) μ
  have h₂ := mul_legendre (m := m) (n := n + 3) (by omega) μ
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
    show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega] at *
  have hc : supolfC m (n + 2) = epsilon m (n + 3) * epsilon m (n + 4) := supolfC_eq (by omega)
  have hd : supolfD m (n + 2) = epsilon m (n + 2) ^ 2 + epsilon m (n + 3) ^ 2 := supolfD_eq (by omega)
  rw [show n + 2 + 2 = n + 4 by omega, hc, hd, supolfC_eq (by omega : m ≤ n),
    eq_div_iff (mul_pos (epsilon_pos (by omega)) (epsilon_pos (by omega))).ne']
  linear_combination -epsilon m (n + 3) * h₂ - μ * h₁ - epsilon m (n + 2) * h₀

/-- `DLK` of `SUPOLF`: the classical Legendre polynomials, with value 1 at `μ = 1`. -/
noncomputable def bonnet (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => μ
  | n + 2 => (2 * n + 3) / (n + 2) * μ * bonnet μ (n + 1) - (n + 1) / (n + 2) * bonnet μ n

/-- **The branch `m = 0` of `SUPOLF`.** -/
theorem legendre_order_zero (n : ℕ) (μ : ℝ) : legendre 0 n μ = bonnet μ n * √(2 * n + 1) := by
  have he (n : ℕ) : epsilon 0 (n + 1) = (n + 1) / (√(2 * n + 1) * √(2 * n + 3)) := by
    have := epsilon_add_eq (m := 0) (j := n + 1) (x := (n + 1) / (√(2 * n + 1) * √(2 * n + 3))) (by omega)
      (by positivity) (by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        congr 1 <;> ring)
    rwa [zero_add] at this
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [legendre_zero, legendreScale, bonnet]
    | 1 =>
      have := legendre_one 0 μ
      norm_num [legendreScale, bonnet] at this ⊢
      linarith
    | n + 2 =>
      have h := mul_legendre (m := 0) (n := n + 1) (by omega) μ
      rw [Nat.add_sub_cancel, he (n + 1), he n, ih n (by omega), ih (n + 1) (by omega)] at h
      have h₁ : 0 < √(2 * n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
      have h₃ : 0 < √(2 * n + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
      have h₅ : 0 < √(2 * n + 5 : ℝ) := Real.sqrt_pos.2 (by positivity)
      have q₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 3 by positivity)
      push_cast at h ⊢
      rw [show (2 * ((n : ℝ) + 1) + 1) = 2 * n + 3 by ring, show (2 * ((n : ℝ) + 1) + 3) = 2 * n + 5 by ring] at h
      rw [show (2 * ((n : ℝ) + 2) + 1) = 2 * n + 5 by ring, bonnet]
      generalize √(2 * n + 3 : ℝ) = a at *
      generalize √(2 * n + 5 : ℝ) = b at *
      field_simp at h ⊢
      linear_combination -h + b * μ * bonnet μ (n + 1) * q₃

/-- **The branch `m = 1` of `SUPOLF`.** -/
theorem legendre_order_one (n : ℕ) {μ : ℝ} (hμ : μ ^ 2 < 1) : legendre 1 (n + 1) μ
    = (n + 1) * (bonnet μ n - μ * bonnet μ (n + 1)) / √(1 - μ ^ 2) * √((2 * n + 3) / ((n + 1) * (n + 2))) := by
  have h₀ : 0 < 1 - μ ^ 2 := by linarith
  have hs := Real.sq_sqrt h₀.le
  have hs' := Real.sqrt_pos.2 h₀
  have he (n : ℕ) : epsilon 1 (n + 2) = √(n + 1) * √(n + 3) / (√(2 * n + 3) * √(2 * n + 5)) := by
    have := epsilon_add_eq (m := 1) (j := n + 1) (x := √(n + 1) * √(n + 3) / (√(2 * n + 3) * √(2 * n + 5)))
      (by omega) (by positivity) (by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        congr 1 <;> ring)
    rwa [show 1 + (n + 1) = n + 2 by omega] at this
  have key (n : ℕ) : legendre 1 (n + 1) μ * √(1 - μ ^ 2)
      = (n + 1) * (bonnet μ n - μ * bonnet μ (n + 1)) * (√(2 * n + 3) / (√(n + 1) * √(n + 2))) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 =>
        have := legendre_zero 1 μ
        norm_num [legendreScale, bonnet] at this ⊢
        rw [this]
        linear_combination √3 / √2 * hs
      | 1 =>
        have := legendre_one 1 μ
        norm_num [legendreScale, bonnet] at this ⊢
        rw [this]
        have h₂ : 0 < √(2 : ℝ) := by positivity
        have h₃ : 0 < √(3 : ℝ) := by positivity
        have q₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
        field_simp
        linear_combination μ * (q₃ * (1 - μ ^ 2) + √3 ^ 2 * hs)
      | n + 2 =>
        have h := mul_legendre (m := 1) (n := n + 2) (by omega) μ
        have i₀ := ih n (by omega)
        have i₁ := ih (n + 1) (by omega)
        have hx := he (n + 1)
        have b₂ : bonnet μ (n + 2) = (2 * n + 3) / (n + 2) * μ * bonnet μ (n + 1)
          - (n + 1) / (n + 2) * bonnet μ n := rfl
        have b₃ : bonnet μ (n + 3) = (2 * (n + 1 : ℕ) + 3) / ((n + 1 : ℕ) + 2) * μ * bonnet μ (n + 2)
          - ((n + 1 : ℕ) + 1) / ((n + 1 : ℕ) + 2) * bonnet μ (n + 1) := rfl
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hx i₁ b₃ ⊢
        rw [show (n + 1 + 1 : ℝ) = n + 2 by ring, show (n + 1 + 3 : ℝ) = n + 4 by ring,
          show (2 * (n + 1) + 3 : ℝ) = 2 * n + 5 by ring, show (2 * (n + 1) + 5 : ℝ) = 2 * n + 7 by ring] at hx
        rw [show (n + 1 + 1 : ℝ) = n + 2 by ring, show (n + 1 + 2 : ℝ) = n + 3 by ring,
          show (2 * (n + 1) + 3 : ℝ) = 2 * n + 5 by ring] at i₁ b₃
        rw [show (n + 2 + 1 : ℝ) = n + 3 by ring, show (n + 2 + 2 : ℝ) = n + 4 by ring,
          show (2 * (n + 2) + 3 : ℝ) = 2 * n + 7 by ring]
        rw [show n + 2 - 1 = n + 1 by omega, he n, hx] at h
        have p₁ : 0 < √(n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have p₂ : 0 < √(n + 2 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have p₃ : 0 < √(n + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have p₄ : 0 < √(n + 4 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have r₃ : 0 < √(2 * n + 3 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have r₅ : 0 < √(2 * n + 5 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have r₇ : 0 < √(2 * n + 7 : ℝ) := Real.sqrt_pos.2 (by positivity)
        have q₂ := Real.sq_sqrt (show (0 : ℝ) ≤ n + 2 by positivity)
        have q₃ := Real.sq_sqrt (show (0 : ℝ) ≤ n + 3 by positivity)
        have q₅ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 5 by positivity)
        have hX : (n + 2) * (n + 3) * (bonnet μ (n + 2) - μ * bonnet μ (n + 3))
            = (2 * n + 5) * (n + 2) * μ * (bonnet μ (n + 1) - μ * bonnet μ (n + 2))
              - (n + 1) * (n + 3) * (bonnet μ n - μ * bonnet μ (n + 1)) := by
          rw [b₃, b₂]
          field_simp
          ring
        generalize √(n + 1 : ℝ) = a₁ at *
        generalize √(n + 2 : ℝ) = a₂ at *
        generalize √(n + 3 : ℝ) = a₃ at *
        generalize √(n + 4 : ℝ) = a₄ at *
        generalize √(2 * n + 3 : ℝ) = c₃ at *
        generalize √(2 * n + 5 : ℝ) = c₅ at *
        generalize √(2 * n + 7 : ℝ) = c₇ at *
        generalize bonnet μ n - μ * bonnet μ (n + 1) = X₀ at *
        generalize bonnet μ (n + 1) - μ * bonnet μ (n + 2) = X₁ at *
        generalize bonnet μ (n + 2) - μ * bonnet μ (n + 3) = X₂ at *
        have h' := congrArg (· * √(1 - μ ^ 2)) h
        simp only [add_mul, mul_assoc] at h'
        rw [show n + 2 = n + 1 + 1 from rfl, i₁, i₀] at h'
        change legendre 1 (n + 1 + 1 + 1) μ * √(1 - μ ^ 2) = _
        generalize legendre 1 (n + 1 + 1 + 1) μ * √(1 - μ ^ 2) = Y at *
        field_simp at h' ⊢
        refine mul_left_cancel₀ (show (n + 2 : ℝ) ≠ 0 by positivity) ?_
        linear_combination -h' - a₃ * a₄ * Y * q₂ + μ * (n + 2) * X₁ * c₇ * q₅ - (n + 1) * X₀ * c₇ * q₃
          - c₇ * hX
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), div_mul_eq_mul_div, eq_div_iff hs'.ne']
  exact key n

end Bjerknes.Spectral

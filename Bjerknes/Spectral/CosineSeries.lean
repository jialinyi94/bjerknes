module

public import Bjerknes.Spectral.GaussianLatitudes
public import Bjerknes.Spectral.LegendreProgram

/-!
# How the program computes Gaussian latitudes

`SUGAW` finds the angle `θ` of each Gaussian latitude from the pole with Newton's method (`GAWL`, `CPLEDN`). It
evaluates the Legendre polynomial as a sum of cosines whose coefficients come from `SULEG`
(`contrib/ectrans/src/trans/internal/`, CY48R1.1).

* `cosineValue_eq`: **the sum is the normalised Legendre polynomial** at `cos θ`. The series is classical.
* `hasDerivAt_cosineValue`: the other sum is its derivative.
* `newtonStep_eq_self_iff`: a step is possible and changes nothing exactly at the Gaussian latitudes.
* `latitudeWeight_eq_cosine`: the weight of the program is that of Gaussian quadrature.

Not proved: that the iteration converges from the first guess of the program, and to the right row. The program
stops when a step is below a small tolerance, and with an error after more than 20 calls of `CPLEDN`. The last call
only computes the weight.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset

/-- `1 · 3 ⋯ (2 k - 1) / (2 · 4 ⋯ 2 k)`, which is `k.centralBinom / 4 ^ k`. -/
noncomputable def halfBinomial : ℕ → ℝ
  | 0 => 1
  | k + 1 => halfBinomial k * ((2 * k + 1) / (2 * k + 2))

private noncomputable def cosineSum (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), halfBinomial k * halfBinomial (n - k) * Real.cos ((n - 2 * k) * θ)

private theorem cosineSum_step (n : ℕ) (θ : ℝ) : (n + 2) * cosineSum (n + 2) θ
    = (2 * n + 3) * (Real.cos θ * cosineSum (n + 1) θ) - (n + 1) * cosineSum n θ := by
  have hc : Real.cos θ * cosineSum (n + 1) θ
      = (∑ k ∈ range (n + 2), halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n + 2 - 2 * k) * θ)) / 2
        + (∑ k ∈ range (n + 2), halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n - 2 * k) * θ)) / 2 := by
    rw [cosineSum, mul_sum, sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h₁ := Real.cos_add (((n + 1 : ℕ) - 2 * k) * θ) θ
    have h₂ := Real.cos_sub (((n + 1 : ℕ) - 2 * k) * θ) θ
    rw [show ((n + 1 : ℕ) - 2 * (k : ℝ)) * θ + θ = (n + 2 - 2 * k) * θ by push_cast; ring] at h₁
    rw [show ((n + 1 : ℕ) - 2 * (k : ℝ)) * θ - θ = (n - 2 * k) * θ by push_cast; ring] at h₂
    rw [h₁, h₂]
    ring
  have mid : ∀ k ∈ range (n + 1), (n + 2 : ℝ) * (halfBinomial (k + 1) * halfBinomial (n + 2 - (k + 1))
      * Real.cos (((n + 2 : ℕ) - 2 * (k + 1 : ℕ)) * θ))
      = (2 * n + 3) * (halfBinomial (k + 1) * halfBinomial (n + 1 - (k + 1)) * Real.cos ((n + 2 - 2 * (k + 1 : ℕ)) * θ) / 2
        + halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n - 2 * k) * θ) / 2)
        - (n + 1) * (halfBinomial k * halfBinomial (n - k) * Real.cos ((n - 2 * k) * θ)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [show k + j + 2 - (k + 1) = j + 1 by omega, show k + j + 1 - (k + 1) = j by omega,
      show k + j + 1 - k = j + 1 by omega, show k + j - k = j by omega]
    push_cast
    rw [show ((k : ℝ) + j + 2 - 2 * (k + 1)) = k + j - 2 * k by ring]
    simp only [halfBinomial]
    field_simp
    ring
  have hsum := sum_congr rfl mid
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div] at hsum
  have h₂ : cosineSum (n + 2) θ = ∑ k ∈ range (n + 1), halfBinomial (k + 1) * halfBinomial (n + 2 - (k + 1))
        * Real.cos (((n + 2 : ℕ) - 2 * (k + 1 : ℕ)) * θ)
      + 2 * (halfBinomial (n + 2) * Real.cos ((n + 2) * θ)) := by
    rw [cosineSum, sum_range_succ, sum_range_succ']
    simp only [show halfBinomial 0 = 1 from rfl, Nat.sub_self, Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero]
    rw [show (((n + 2 : ℕ) : ℝ) - 2 * ((n + 2 : ℕ) : ℝ)) * θ = -((n + 2) * θ) by push_cast; ring, Real.cos_neg,
      show ((n + 2 : ℕ) : ℝ) * θ = (n + 2) * θ by push_cast; ring]
    ring
  have a₁ : ∑ k ∈ range (n + 2), halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n + 2 - 2 * k) * θ)
      = ∑ k ∈ range (n + 1), halfBinomial (k + 1) * halfBinomial (n + 1 - (k + 1))
        * Real.cos ((n + 2 - 2 * (k + 1 : ℕ)) * θ) + halfBinomial (n + 1) * Real.cos ((n + 2) * θ) := by
    rw [sum_range_succ']
    simp [halfBinomial]
  have a₂ : ∑ k ∈ range (n + 2), halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n - 2 * k) * θ)
      = ∑ k ∈ range (n + 1), halfBinomial k * halfBinomial (n + 1 - k) * Real.cos ((n - 2 * k) * θ)
        + halfBinomial (n + 1) * Real.cos ((n + 2) * θ) := by
    rw [sum_range_succ, Nat.sub_self, show ((n : ℝ) - 2 * (n + 1 : ℕ)) * θ = -((n + 2) * θ) by push_cast; ring,
      Real.cos_neg]
    simp [halfBinomial]
  have e : (n + 2 : ℝ) * (2 * halfBinomial (n + 2)) = (2 * n + 3) * halfBinomial (n + 1) := by
    rw [halfBinomial]
    push_cast
    field_simp
    ring
  rw [hc, a₁, a₂, h₂, cosineSum]
  linear_combination hsum + Real.cos ((n + 2) * θ) * e

/-- The classical series. -/
theorem bonnet_cos (n : ℕ) (θ : ℝ) : bonnet (Real.cos θ) n
    = ∑ k ∈ range (n + 1), halfBinomial k * halfBinomial (n - k) * Real.cos ((n - 2 * k) * θ) := by
  change _ = cosineSum n θ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bonnet, cosineSum, halfBinomial]
    | 1 =>
      norm_num [bonnet, cosineSum, halfBinomial, sum_range_succ]
      ring
    | n + 2 =>
      rw [bonnet, ih n (by omega), ih (n + 1) (by omega)]
      have := cosineSum_step n θ
      field_simp
      linear_combination -this

/-- `ZFN(n, n - 2 k)` of `SULEG`. -/
noncomputable def cosineCoefficient (n : ℕ) : ℕ → ℝ
  | 0 => 2 * ∏ j ∈ range n, √(1 - 1 / 4 / (j + 1) ^ 2)
  | k + 1 => cosineCoefficient n k * ((2 * k + 1) * (2 * n - 2 * k)) / ((2 * k + 2) * (2 * n - 2 * k - 1))

theorem cosineCoefficient_eq {n k : ℕ} (hk : k ≤ n) :
    cosineCoefficient n k = 2 * √(2 * n + 1) * (halfBinomial k * halfBinomial (n - k)) := by
  induction k with
  | zero =>
    rw [cosineCoefficient, Nat.sub_zero, show halfBinomial 0 = 1 from rfl, one_mul, mul_assoc]
    congr 1
    clear hk
    induction n with
    | zero => simp [halfBinomial]
    | succ n ih =>
      have h₁ : 0 < √(2 * n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
      have q₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n + 1 by positivity)
      rw [prod_range_succ, ih, halfBinomial, show (1 - 1 / 4 / ((n : ℝ) + 1) ^ 2)
        = ((2 * n + 1) * (2 * n + 3)) / (2 * n + 2) ^ 2 by field_simp; ring, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        show (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * n + 3 by push_cast; ring]
      field_simp
      linear_combination halfBinomial n * q₁
  | succ k ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [cosineCoefficient, ih (by omega), show k + 1 + j - k = j + 1 by omega, Nat.add_sub_cancel_left, halfBinomial,
      halfBinomial]
    push_cast
    rw [show (2 * ((k : ℝ) + 1 + j) - 2 * k) = 2 * j + 2 by ring, show (2 * (j : ℝ) + 2 - 1) = 2 * j + 1 by ring]
    field_simp

/-- `ZDLK` of `CPLEDN`, which starts from half the constant term if `n` is even. -/
noncomputable def cosineValue (n : ℕ) (θ : ℝ) : ℝ :=
  (if Even n then cosineCoefficient n (n / 2) / 2 else 0)
    + ∑ k ∈ range ((n + 1) / 2), cosineCoefficient n k * Real.cos ((n - 2 * k : ℝ) * θ)

/-- **The series of `CPLEDN` is the normalised Legendre polynomial** at the sine of latitude `cos θ`. -/
theorem cosineValue_eq (n : ℕ) (θ : ℝ) : cosineValue n θ = legendre 0 n (Real.cos θ) := by
  let f (k : ℕ) : ℝ := √(2 * n + 1) * (halfBinomial k * halfBinomial (n - k)) * Real.cos ((n - 2 * k) * θ)
  have hf (k : ℕ) (hk : k ≤ n) : f (n - k) = f k := by
    simp only [f]
    rw [Nat.sub_sub_self hk, Nat.cast_sub hk, show ((n : ℝ) - 2 * (n - k)) * θ = -((n - 2 * k) * θ) by ring,
      Real.cos_neg]
    ring
  have hl : legendre 0 n (Real.cos θ) = ∑ k ∈ range (n + 1), f k := by
    rw [legendre_order_zero, bonnet_cos, sum_mul]
    exact sum_congr rfl fun k _ => by simp only [f]; ring
  have hc : ∑ k ∈ range ((n + 1) / 2), cosineCoefficient n k * Real.cos ((n - 2 * k : ℝ) * θ)
      = ∑ k ∈ range ((n + 1) / 2), 2 * f k :=
    sum_congr rfl fun k hk => by
      rw [cosineCoefficient_eq (by have := Finset.mem_range.1 hk; omega)]
      simp only [f]
      ring
  rw [hl, cosineValue, hc]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have h₁ : ∑ i ∈ range q, f (q + 1 + i) = ∑ k ∈ range q, f k := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [← hf i (by omega)]
      congr 1
      omega
    have h₂ : cosineCoefficient (2 * q) (2 * q / 2) / 2 = f q := by
      rw [show 2 * q / 2 = q by omega, cosineCoefficient_eq (by omega)]
      simp only [f]
      rw [show (((2 * q : ℕ) : ℝ) - 2 * q) * θ = 0 by push_cast; ring, Real.cos_zero]
      ring
    rw [ite_eq_left (even_two_mul q), h₂, show (2 * q + 1) / 2 = q by omega, ← mul_sum,
      show 2 * q + 1 = q + 1 + q by omega, sum_range_add f (q + 1) q, h₁, sum_range_succ]
    ring
  · have h₁ : ∑ i ∈ range (q + 1), f (q + 1 + i) = ∑ k ∈ range (q + 1), f k := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [← hf i (by omega)]
      congr 1
      omega
    rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one q)), show (2 * q + 1 + 1) / 2 = q + 1 by omega,
      ← mul_sum, show 2 * q + 1 + 1 = q + 1 + (q + 1) by omega, sum_range_add f (q + 1) (q + 1), h₁]
    ring

/-- `ZDLLDN` of `CPLEDN`. -/
noncomputable def cosineDerivative (n : ℕ) (θ : ℝ) : ℝ :=
  -∑ k ∈ range ((n + 1) / 2), cosineCoefficient n k * (n - 2 * k) * Real.sin ((n - 2 * k : ℝ) * θ)

/-- It is the derivative with respect to `θ`. -/
theorem hasDerivAt_cosineValue (n : ℕ) (θ : ℝ) : HasDerivAt (cosineValue n) (cosineDerivative n θ) θ := by
  have h := HasDerivAt.fun_sum (u := range ((n + 1) / 2)) fun k _ =>
    (((hasDerivAt_id θ).const_mul (n - 2 * k : ℝ)).cos).const_mul (cosineCoefficient n k)
  refine ((h.const_add (if Even n then cosineCoefficient n (n / 2) / 2 else 0))).congr_deriv ?_
  rw [cosineDerivative, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by simp only [id]; ring

/-- One step of Newton's method in `CPLEDN`. -/
noncomputable def newtonStep (N : ℕ) (θ : ℝ) : ℝ := θ - cosineValue N θ / cosineDerivative N θ

/-- **The weight of `CPLEDN`.** -/
theorem latitudeWeight_eq_cosine {N : ℕ} (j : Fin N) {θ : ℝ} (hθ : Real.cos θ = latitude N j) :
    latitudeWeight N j = (2 * N + 1) / cosineDerivative N θ ^ 2 := by
  rw [latitudeWeight_eq j hθ, ← funext (cosineValue_eq N), (hasDerivAt_cosineValue N θ).deriv]

theorem cosineDerivative_ne_zero {N : ℕ} (j : Fin N) {θ : ℝ} (hθ : Real.cos θ = latitude N j) :
    cosineDerivative N θ ≠ 0 := by
  intro h
  have := latitudeWeight_pos j
  rw [latitudeWeight_eq_cosine j hθ, h] at this
  simp at this

/-- **A Newton step is possible and changes nothing exactly at the Gaussian latitudes.** -/
theorem newtonStep_eq_self_iff {N : ℕ} {θ : ℝ} :
    (cosineDerivative N θ ≠ 0 ∧ newtonStep N θ = θ) ↔ ∃ j, Real.cos θ = latitude N j := by
  rw [← legendre_eq_zero_iff, ← cosineValue_eq]
  constructor
  · rintro ⟨h, h'⟩
    rwa [newtonStep, sub_eq_self, div_eq_zero_iff, or_iff_left h] at h'
  · intro h
    obtain ⟨j, hj⟩ := legendre_eq_zero_iff.1 ((cosineValue_eq N θ).symm.trans h)
    exact ⟨cosineDerivative_ne_zero j hj, by rw [newtonStep, h, zero_div, sub_zero]⟩

end Bjerknes.Spectral

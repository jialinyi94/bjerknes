module

public import Bjerknes.Spectral.LegendreProgram
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The cosine series of the Legendre polynomials

-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset

/-- `1 · 3 ⋯ (2 k - 1) / (2 · 4 ⋯ 2 k)`. -/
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
  rw [hc, sum_range_succ', sum_range_succ (n := n + 1), cosineSum, sum_range_succ, sum_range_succ', cosineSum]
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
  sorry

/-- The classical series. -/
theorem bonnet_cos (n : ℕ) (θ : ℝ) : bonnet (Real.cos θ) n
    = ∑ k ∈ range (n + 1), halfBinomial k * halfBinomial (n - k) * Real.cos ((n - 2 * k) * θ) := by
  change _ = cosineSum n θ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bonnet, cosineSum, halfBinomial]
    | 1 =>
      simp [bonnet, cosineSum, halfBinomial, sum_range_succ]
      sorry
    | n + 2 =>
      rw [bonnet, ih n (by omega), ih (n + 1) (by omega)]
      have := cosineSum_step n θ
      field_simp
      linear_combination -this

end Bjerknes.Spectral

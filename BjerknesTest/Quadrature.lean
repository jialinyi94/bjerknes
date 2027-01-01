module

import Bjerknes.Spectral.CosineSeries

/-!
# Examples for Gaussian latitudes
-/

open Bjerknes.Spectral Polynomial

namespace BjerknesTest.Quadrature

/-- With two rows the latitudes are at `μ = ±1/√3`. -/
theorem isGaussian_two : IsGaussian 2 ![1 / √3, -(1 / √3)] := by
  have h₃ : 0 < √(3 : ℝ) := by positivity
  have h (μ : ℝ) : (legendrePoly 0 2).eval μ = √5 * (3 * μ ^ 2 - 1) / 2 := by
    have := legendre_order_zero 2 μ
    norm_num [legendre, legendreScale, bonnet] at this
    rw [this]
    ring
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    rw [h]
    fin_cases j <;> norm_num [div_pow]

example : latitude 2 = ![1 / √3, -(1 / √3)] :=
  (existsUnique_isGaussian 2).unique (isGaussian_latitude 2) isGaussian_two

/-- Two rows integrate `μ ^ 3 + μ ^ 2` exactly. -/
example : ∑ j, latitudeWeight 2 j * (X ^ 3 + X ^ 2 : ℝ[X]).eval (latitude 2 j)
    = (∫ μ in (-1)..1, (X ^ 3 + X ^ 2 : ℝ[X]).eval μ) / 2 :=
  sum_latitudeWeight_eval (by compute_degree!)

/-- For `N` rows the degree `2 N` is too high: the sum is 0, the integral is not. -/
example (N : ℕ) : ∑ j, latitudeWeight N j * (legendre 0 N (latitude N j) * legendre 0 N (latitude N j)) = 0
    ∧ (∫ μ in (-1)..1, legendre 0 N μ * legendre 0 N μ) / 2 = 1 := by
  refine ⟨Finset.sum_eq_zero fun j _ => ?_, by rw [integral_legendre_mul (by omega) (by omega), ite_eq_left rfl]⟩
  rw [legendre_eq_zero_iff.2 ⟨j, rfl⟩, mul_zero, mul_zero]

/-- T21 on 32 rows: the functions of order 5 with degrees 21 and 19 are orthogonal on the grid. -/
example : ∑ j, latitudeWeight 32 j * (legendre 5 21 (latitude 32 j) * legendre 5 19 (latitude 32 j)) = 0 :=
  sum_legendre_mul (by norm_num) (by norm_num) (by norm_num)

/-- The degree 2 series of `CPLEDN`. -/
example (θ : ℝ) : cosineValue 2 θ = √5 * (1 / 4 + 3 / 4 * Real.cos (2 * θ)) := by
  rw [cosineValue, cosineCoefficient_eq (by norm_num)]
  norm_num [cosineCoefficient_eq, halfBinomial]
  ring

end BjerknesTest.Quadrature

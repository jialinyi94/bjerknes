module

import Bjerknes.Spectral.LegendreTransform

/-!
# Examples for the Legendre transform
-/

open Bjerknes.Spectral

namespace BjerknesTest.LegendreTransform

/-- T21 on 32 rows, all of them used: the coefficients of wavenumber 5 come back. -/
example (x : ℕ → ℂ) : analysis 5 16 16 (fun j => synthesis 5 21 x (latitude 32 j)) 12 = x 12 :=
  analysis_synthesis_eq (by norm_num) x (by decide)

/-- The program gets the same from the northern rows. -/
example (x : ℕ → ℂ) : hemisphereAnalysis 5 16 16 (fun j => synthesis 5 21 x (latitude 32 j)) 12 = x 12 := by
  rw [hemisphereAnalysis_eq (by norm_num)]
  exact analysis_synthesis_eq (by norm_num) x (by decide)

/-- If wavenumber 20 is left out on the 2 rows nearest to each pole, some field does not come back. -/
example : ¬∀ x : ℕ → ℂ, ∀ n ∈ Finset.Icc 20 21,
    analysis 20 16 14 (fun j => synthesis 20 21 x (latitude 32 j)) n = x n := by
  rw [analysis_synthesis_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With as many rows as the truncation it fails: on 2 rows the function of degree 2 is zero. -/
example : analysis 0 1 1 (fun j => synthesis 0 2 (Pi.single 2 1) (latitude 2 j)) 2 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [legendre_eq_zero_iff.2 ⟨j, rfl⟩]
  simp

end BjerknesTest.LegendreTransform

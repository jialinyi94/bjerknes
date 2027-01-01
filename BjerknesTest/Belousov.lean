module

import Bjerknes.Spectral.Belousov

/-!
# Examples for the recurrence of Belousov
-/

open Bjerknes.Spectral

namespace BjerknesTest.Belousov

/-- The first function that `SUPOL` computes with the recurrence, at latitude 30 degrees. -/
example : legendre 2 3 (1 / 2) = belousovC 2 3 * legendre 0 1 (1 / 2) - belousovD 2 3 * legendre 0 2 (1 / 2) * (1 / 2)
    + belousovE 2 3 * legendre 2 2 (1 / 2) * (1 / 2) :=
  legendre_belousov le_rfl (by norm_num) (by norm_num)

/-- Its coefficients. -/
example : belousovC 2 3 = √(56 / 45) ∧ belousovD 2 3 = √(56 / 75) ∧ belousovE 2 3 = √(7 / 25) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [belousovC, belousovD, belousovE]

/-- On the equator the function of order 1 and degree 1 is `√(3 / 2)`, and the cosine series gives this. -/
example : legendre 1 1 0 = √(3 / 2) ∧ legendre 1 1 0 = -cosineDerivative 1 (Real.pi / 2) / √(1 * (1 + 1)) := by
  constructor
  · simp [legendre_zero, legendreScale]
  · have := legendre_one_eq_cosine one_pos (θ := Real.pi / 2) (by simp)
    simpa using this

end BjerknesTest.Belousov

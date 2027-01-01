module

import Bjerknes.Column.Continuity
import Bjerknes.Column.TwoLevels

/-!
# Examples: layer coefficients and continuity with the two-layer operator of OpenIFS

The upper layer keeps part of its thickness when surface pressure changes: the half-level
coefficients are `A = 0, 20000, 0` Pa and `B = 0, 1/5, 1`, and `eta` is 0, 1/2, 1.
-/

open Bjerknes.Column Finset

namespace BjerknesTest.Continuity

noncomputable def dA : ℕ → ℝ
  | 0 => 20000
  | _ => -20000

noncomputable def dB : ℕ → ℝ
  | 0 => 1 / 5
  | _ => 4 / 5

/-- The rescaled coefficients. -/
noncomputable def b : ℕ → ℝ := adjustedB 2 twoLevelMatrix (fun _ => 2) dB

noncomputable def a : ℕ → ℝ := adjustedA 2 twoLevelMatrix (fun _ => 2) 101325 dA b

/-- Before rescaling, `dB` does not integrate to 1, so the rescaling is needed. -/
theorem integral_dB : integralOfDiff 2 twoLevelMatrix (fun _ => 2) dB 2 = 8867 / 8855 := by
  norm_num [integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix, dB]

theorem integral_b : integralOfDiff 2 twoLevelMatrix (fun _ => 2) b 2 = 1 :=
  integral_adjustedB (by rw [integral_dB]; norm_num)

theorem factor_ne_zero : adjustmentFactor 2 twoLevelMatrix (fun _ => 2) 101325 dA b ≠ 0 := by
  norm_num [adjustmentFactor, integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix, dA, b,
    adjustedB, integral_dB, dB]

theorem integral_a : integralOfDiff 2 twoLevelMatrix (fun _ => 2) a 2 = 0 :=
  integral_adjustedA integral_b factor_ne_zero

/-- All hypotheses of `integral_thickness_surface` are met. -/
example (ps : ℝ) :=
  integral_thickness_surface (n := 2) (M := twoLevelMatrix) (r := fun _ => 2) (dA := dA)
    (dB := dB) (p₀ := 101325) (ps := ps) (by rw [integral_dB]; norm_num) factor_ne_zero

/-- Nothing flows through the surface, whatever the flux divergence. -/
example (q : ℕ → ℝ) := verticalFlux_surface integral_b q

/-- A surface pressure that follows its tendency. -/
example (q : ℕ → ℝ) :=
  hasDerivAt_pressure (n := 2) (M := twoLevelMatrix) (r := fun _ => 2) (dA := a) (dB := b) (q := q)
    (((hasDerivAt_id (0 : ℝ)).const_mul
      (surfacePressureTendency 2 twoLevelMatrix (fun _ => 2) q)).congr_deriv (mul_one _)) 0

/-- Uniform divergence of 1e-5 per second at 1000 hPa. -/
example := surfacePressureTendency_uniform (ps := 100000) (1 / 100000) integral_a integral_b

/-- The upper layer has positive pressure, so `ω / p` is defined there. -/
example : pressureVelocity 2 twoLevelMatrix (fun _ => 2)
    (integralOfDiff 2 twoLevelMatrix (fun _ => 2) b)
    (integralOfDiff 2 twoLevelMatrix (fun _ => 2) (thickness a b 100000)) (fun _ => 0)
    (fluxDivergence (fun _ => 1 / 100000) (thickness a b 100000) b fun _ => 0) 0
      = -(1 / 100000) :=
  pressureVelocity_uniform _ (by
    norm_num [integralOfDiff, integralAbove, sum_range_succ, twoLevelMatrix, thickness, a,
      adjustedA, adjustmentFactor, b, adjustedB, integral_dB, dA, dB])

end BjerknesTest.Continuity

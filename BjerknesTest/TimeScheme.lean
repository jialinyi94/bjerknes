module

import Bjerknes.Advection.TimeScheme
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Examples for the time step of the semi-Lagrangian scheme
-/

open Bjerknes.Advection Bjerknes.Column

namespace BjerknesTest.TimeScheme

/-- **A parcel that moves from 0 to 1 in a time unit**, where the rate of change at position `y` and time `t` is
`2 * y + 4 * t`. Along the path this is `6 * t`, so the exact change is 3. The implicit part is the function
`y - t`, with decentring 0.05, which is not the default. -/
example :
    let R : ℝ → ℝ → ℝ := fun y t => 1 / 2 * (2 * y + 4 * t)
    let S : ℝ → ℝ → ℝ := fun y t => 1 / 2 * (y - t)
    3 + (1 + 0.05) * S 1 1 = stepSum 0.05 0 (R 0 0) (S 0 0) (R 0 (-1)) (S 0 (-1)) (R 1 0) (S 1 0) := by
  have h := stepSum_exact (h := 1 / 2) (by norm_num) (0 : ℝ) 1 0 4 0 (-1) 0.05 ((2 : ℝ) • LinearMap.id) LinearMap.id
    (x := fun t => 3 * t ^ 2) fun t => by
      have d := (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
      refine d.congr_deriv ?_
      simp [linearField]
      ring
  norm_num [linearField] at h ⊢
  linarith

/-- For a rate that is quadratic in time the scheme makes an error. -/
example :
    let R : ℝ → ℝ := fun t => 1 / 2 * t ^ 2
    ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 ∧ stepSum 0 0 (R 0) 0 (R (-1)) 0 (R 0) 0 = -1 / 2 := by
  norm_num [stepSum, atDeparture, Bjerknes.Advection.residual, integral_pow]

/-- **In the first time step**, where the present values take the place of the previous ones, the scheme makes an error
even for the rate `t`. -/
example :
    let R : ℝ → ℝ := fun t => 1 / 2 * t
    ∫ t in (0 : ℝ)..1, t = 1 / 2 ∧ stepSum 0 0 (R 0) 0 (R 0) 0 (R 0) 0 = 0 := by
  norm_num [stepSum, atDeparture, Bjerknes.Advection.residual, integral_id]

/-- Coefficients of surface pressure in two layers. -/
noncomputable def share (i : ℕ) : ℝ := if i = 0 then 1 / 4 else 3 / 4

/-- Wind times the gradient of surface pressure in the two layers. -/
def wind (i : ℕ) : ℝ := if i = 0 then 5 else 7

/-- Two layers, with a sum as the integral. The wind blows along the gradient of surface pressure, but without
divergence. Then the sum over the column is zero. -/
example (h ps : ℝ) :
    integralOfDiff 2 (fun _ _ => 1) (fun _ => 1) (fun i => share i * pressureRate h (wind i / ps) 0
      (integralOfDiff 2 (fun _ _ => 1) (fun _ => 1) (fluxDivergence (fun _ => 0) (fun _ => 100) share wind) 2) ps) 2
      = 0 := by
  have unit : integralOfDiff 2 (fun _ _ => 1) (fun _ => 1) share 2 = 1 := by
    norm_num [integralOfDiff, integralAbove, Finset.sum_range_succ, share]
  rw [pressureRate_integral unit h (fun _ => 0) (fun _ => 100) wind (fun _ => 0) ps]
  simp [integralOfDiff, integralAbove]

end BjerknesTest.TimeScheme

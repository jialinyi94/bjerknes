module

import Bjerknes.Column.Continuous
import Bjerknes.Column.Derivation

/-!
# Examples: two columns in hydrostatic balance, and one discrete layer
-/

open Bjerknes.Column Set

namespace BjerknesTest.Continuous

/-- A column 1000 m deep with constant density 1 kg/m³, `g = 10` and `R = 287`. Its temperature
falls with height, from about 348 K to 314 K. -/
theorem constantDensity :
    IsHydrostatic 10 287 0 1000 (fun z => 100000 - 10 * z) (fun _ => 1) fun q => q / 287 where
  balance z _ := by
    have := ((hasDerivAt_id z).const_mul 10).const_sub 100000
    simpa using this.hasDerivWithinAt
  gas z _ := by ring
  pressure_pos z hz := by linarith [hz.2]
  temperature_pos z hz := by have := hz.2; exact div_pos (by linarith) (by norm_num)
  temperature_continuous := by fun_prop

/-- C1 for that column: the integral over pressure gives `g z = 10 * 1000`. -/
example : (10 : ℝ) * (1000 - 0) = ∫ q in (90000 : ℝ)..100000, 287 * (q / 287) / q := by
  have := constantDensity.hypsometric (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- An isothermal column at 250 K, 10 km deep. -/
theorem isothermal : IsHydrostatic 10 287 0 10000
    (fun z => 100000 * Real.exp (-(10 * z) / (287 * 250)))
    (fun z => 100000 * Real.exp (-(10 * z) / (287 * 250)) / (287 * 250)) fun _ => 250 where
  balance z _ := by
    have := ((((hasDerivAt_id z).const_mul 10).neg.div_const (287 * 250)).exp.const_mul 100000)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id, Pi.neg_apply]
    ring
  gas z _ := by ring
  pressure_pos z _ := by positivity
  temperature_pos _ _ := by norm_num
  temperature_continuous := continuousOn_const

/-- C2 applies to it. -/
example := isothermal.isothermal_pressure (by norm_num) (by norm_num)

/-- D1 for a layer between 200 and 1000 hPa. -/
example := integral_eq_delta (toppres := 1 / 10) (R := 287) (i := 0)
  (p := fun k => 20000 + 80000 * k) (fun h => by norm_num at h; exact absurd h.2 (by norm_num))
  (by norm_num) (by norm_num) 250

end BjerknesTest.Continuous

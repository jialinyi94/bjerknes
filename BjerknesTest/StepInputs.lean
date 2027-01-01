module

import Bjerknes.Column.MoistAir
import Bjerknes.Column.PressureGradient
import Bjerknes.Column.WindTendency

/-!
# Examples: moist air, surface pressure and wind tendency

Air with 1 % vapour and 0.1 % cloud water. Gas constants are rounded.
-/

open Bjerknes.Column Finset

namespace BjerknesTest.StepInputs

/-- Gas constants of vapour and of cloud water. -/
noncomputable def gas : Fin 2 → ℝ := ![461, 0]

noncomputable def q : Fin 2 → ℝ := ![1 / 100, 1 / 1000]

/-- All hypotheses of `mixture_pos` are met. -/
theorem gas_pos : 0 < mixture univ 287 gas q :=
  mixture_pos (by norm_num) (fun i _ => by fin_cases i <;> norm_num [gas])
    (fun i _ => by fin_cases i <;> norm_num [q]) (by norm_num [q, Fin.sum_univ_two])

example : mixture univ 287 gas q = 288.453 := by
  norm_num [mixture, gas, q, Fin.sum_univ_two]

/-- Cloud water alone makes the gas constant smaller than that of dry air. -/
example : mixture univ 287 gas ![0, 1 / 1000] < 287 := by
  norm_num [mixture, gas, Fin.sum_univ_two]

/-- Moisture and virtual temperature both vary; the gradient of `R T` needs only the latter. -/
example := hasDerivAt_gasConstant_mul_temperature (Rd := 287) (y := 0)
  (R := fun z => 287 + z ^ 2) (Tv := fun z => 1 / 1000 * z) (fun z => by positivity)
  ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 1000))

/-- The logarithm of surface pressure falls with distance. -/
example := hasDerivAt_surfacePressure ((hasDerivAt_id (0 : ℝ)).const_mul (-1 / 100000))

/-- Without a pressure gradient, friction takes energy from an eastward wind. -/
example (f v : ℝ) :
    10 * eastwardTendency (1 / 100000) f 0 10 v + v * northwardTendency f 0 10 < 0 := by
  rw [kineticEnergy_tendency]
  norm_num

end BjerknesTest.StepInputs

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gas constant and temperature of moist air

`GPRCP`, `CTVTOT` and `GPRT` (`arpifs/adiab/`, CY48R1.1) for one point.

* `mixture_eq`: `GPRCP` returns the mean over dry air and the water species, weighted by mass.
* `mixture_pos`: it is positive when the species make up less than the whole mass.
* `gasConstant_mul_temperature`: after `CTVTOT`, `R T` is the gas constant of dry air times virtual
  temperature.
* `hasDerivAt_gasConstant_mul_temperature`: so the gradient of `R T` that `GPRT` returns is exact,
  although it contains no gradient of moisture.

By default (`LSPRT`) the spectral variable is virtual temperature. Species `i` has mass fraction
`q i`. Vapour has the constants `RV` and `RCPV`; condensed water has the gas constant 0 and the heat
capacity of liquid (`RCW`) or ice (`RCS`). Cloud water, cloud ice, rain and snow take part when the
cloud scheme is on, otherwise only vapour. `GPRCP` also returns `KAPPA`, the quotient of its two
results, which is left out here.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

variable {ι : Type*} {s : Finset ι} {x q : ι → ℝ} {xd : ℝ}

/-- `GPRCP`: property `xd` of dry air, corrected for each species `i` with property `x i`. Used for
the gas constant (`RD`, `R`) and for the heat capacity at constant pressure (`RCPD`, `RCP`). -/
def mixture (s : Finset ι) (xd : ℝ) (x q : ι → ℝ) : ℝ := xd + ∑ i ∈ s, (x i - xd) * q i

/-- **Mass-weighted mean**: dry air has the mass fraction that the species leave. -/
theorem mixture_eq : mixture s xd x q = (1 - ∑ i ∈ s, q i) * xd + ∑ i ∈ s, x i * q i := by
  simp only [mixture, sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-- The gas constant and the heat capacity are positive when some dry air is left. -/
theorem mixture_pos (hd : 0 < xd) (hx : ∀ i ∈ s, 0 ≤ x i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (h : ∑ i ∈ s, q i < 1) : 0 < mixture s xd x q := by
  rw [mixture_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hd)
    (sum_nonneg fun i hi => mul_nonneg (hx i hi) (hq i hi))

/-- `CTVTOT`: temperature from virtual temperature `Tv`; `R` is the gas constant of the mixture. -/
noncomputable def temperature (Rd R Tv : ℝ) : ℝ := Rd * Tv / R

/-- `PRT` in `GPRT`. -/
def gasTemperature (R T : ℝ) : ℝ := R * T

/-- `PRTL` in `GPRT` with `LSPRT`; `Tvx` is the gradient of virtual temperature. -/
def gasTemperatureGradient (Rd Tvx : ℝ) : ℝ := Rd * Tvx

/-- `R T = RD Tv`. -/
theorem gasConstant_mul_temperature {Rd R Tv : ℝ} (hR : R ≠ 0) :
    gasTemperature R (temperature Rd R Tv) = Rd * Tv := by
  rw [gasTemperature, temperature, mul_div_cancel₀ _ hR]

/-- **`GPRT` returns the exact gradient of `R T`.** With `LSPRT` it is `RD` times the gradient of
virtual temperature, for any variation of moisture that keeps `R` nonzero. -/
theorem hasDerivAt_gasConstant_mul_temperature {Rd Tvx y : ℝ} {R Tv : ℝ → ℝ} (hR : ∀ z, R z ≠ 0)
    (h : HasDerivAt Tv Tvx y) :
    HasDerivAt (fun z => gasTemperature (R z) (temperature Rd (R z) (Tv z)))
      (gasTemperatureGradient Rd Tvx) y := by
  simp only [gasConstant_mul_temperature (hR _)]
  exact h.const_mul Rd

end Bjerknes.Column

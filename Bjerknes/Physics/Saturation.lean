module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Saturation humidity

`SATUR` (`arpifs/phys_ec/satur.F90`, CY48R1.1) with the functions of `fcttre.func.h` and the constants of `suphec.F90`.

The saturation vapour pressure over liquid water and over ice are empirical formulas, `overLiquid` and `overIce`. We do
not say that they are right. From `w` degrees below 0 °C up to 0 °C the model takes a mean of the two, which it weights
by `liquidPart`, the part of the cloud that it takes to be liquid. `w` is 23 in general and 38 for convection.

* `saturationHumidity_eq`: **the formula for humidity is exact for ideal gases**: it is the mass of vapour in a mass of
  moist air where vapour has the given pressure.
* `saturationHumidity_pos`, `saturationHumidity_lt`: it is positive and below 3/4. The program caps the ratio of the
  pressures at 1/2, so this needs no condition on temperature or pressure.
* `saturationHumidity_mono`, `saturationHumidity_anti`: it does not decrease with vapour pressure, nor increase with air
  pressure.
* `overIce_le_overLiquid`: above 146 K and up to 0 °C, the pressure over ice is not larger than that over liquid.
* `overMixed_mono`, `satur_mono`: **above 146 K, saturation humidity does not decrease with temperature**, also where the
  model goes from ice to liquid.

Everything is in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

/-- The form of both formulas, `exp (c (T - RTT) / (T - b))`, where `RTT` is 273.16 K. -/
noncomputable def growth (c b T : ℝ) : ℝ := exp (c * (T - 273.16) / (T - b))

/-- `FOEELIQ` without the factor `R2ES`. -/
noncomputable def overLiquid (T : ℝ) : ℝ := growth 17.502 32.19 T

/-- `FOEEICE` without the factor `R2ES`. -/
noncomputable def overIce (T : ℝ) : ℝ := growth 22.587 (-0.7) T

/-- `FOEALFA`, where `w` is 23, and `FOEALFCU`, where it is 38: the liquid part of cloud. It is 0 up to `RTICE` or
`RTICECU`, that is, `273.16 - w`, and 1 from `RTWAT`, 273.16 K. -/
noncomputable def liquidPart (w T : ℝ) : ℝ :=
  min 1 (((max (273.16 - w) (min 273.16 T) - (273.16 - w)) * (1 / w)) ^ 2)

/-- `FOEEWM` and `FOEEWMCU` without the factor `R2ES`. -/
noncomputable def overMixed (w T : ℝ) : ℝ := liquidPart w T * overLiquid T + (1 - liquidPart w T) * overIce T

/-- Specific humidity from the ratio `x` of the pressure of vapour, times the ratio of the gas constants of dry air and
vapour, to the pressure of the air. `r` is `RETV`, the gas constant of vapour over that of dry air, minus 1. -/
noncomputable def humidity (r x : ℝ) : ℝ := x * (1 / (1 - r * x))

/-- The end of `SATUR`: `r` is `RETV`, `p` the pressure of the air, and `e` the saturation vapour pressure times the
ratio of the gas constants of dry air and vapour, which `R2ES` contains. -/
noncomputable def saturationHumidity (r p e : ℝ) : ℝ := humidity r (min (1 / 2) (e / p))

/-- `SATUR`. `e₀` is `R2ES`. `w` is 38 for `KFLAG = 1`. -/
noncomputable def satur (w r e₀ p T : ℝ) : ℝ := saturationHumidity r p (e₀ * overMixed w T)

/-! ### Humidity -/

/-- **The specific humidity of a mixture of ideal gases**: `E` is the pressure of vapour and `p - E` that of dry air.
Their densities are `E / (Rv T)` and `(p - E) / (Rd T)`. -/
theorem saturationHumidity_eq {Rd Rv T p E : ℝ} (hd : 0 < Rd) (hv : 0 < Rv) (hT : 0 < T) (hp : 0 < p) (hE : 0 < E)
    (hEp : E ≤ p) (h : E * (Rd / Rv) / p ≤ 1 / 2) :
    saturationHumidity (Rv / Rd - 1) p (E * (Rd / Rv)) = E / (Rv * T) / ((p - E) / (Rd * T) + E / (Rv * T)) := by
  have a : 0 < Rv * (p - E) + Rd * E := by nlinarith [mul_pos hd hE, mul_nonneg hv.le (sub_nonneg.2 hEp)]
  have b : 1 - (Rv / Rd - 1) * (E * (Rd / Rv) / p) = (Rv * (p - E) + Rd * E) / (Rv * p) := by
    field_simp
    ring
  have c : (p - E) / (Rd * T) + E / (Rv * T) = (Rv * (p - E) + Rd * E) / (Rd * Rv * T) := by
    field_simp
  rw [saturationHumidity, humidity, min_eq_right h, b, c]
  field_simp

theorem humidity_mono {r x y : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1 / 2) :
    humidity r x ≤ humidity r y := by
  have : 0 < 1 - r * y := by nlinarith
  have : r * x ≤ r * y := mul_le_mul_of_nonneg_left h hr
  have : 0 < 1 - r * x := by linarith
  have := hx.trans h
  unfold humidity
  gcongr

variable {w r e₀ p p' e e' T T' : ℝ}

theorem saturationHumidity_pos (hr' : r < 1) (hp : 0 < p) (he : 0 < e) : 0 < saturationHumidity r p e := by
  have x : 0 < min (1 / 2) (e / p) := lt_min (by norm_num) (by positivity)
  have := min_le_left (1 / 2) (e / p)
  exact mul_pos x (one_div_pos.2 (by nlinarith))

theorem saturationHumidity_lt (hr : 0 ≤ r) (hr' : r ≤ 0.61) (hp : 0 < p) (he : 0 < e) :
    saturationHumidity r p e < 3 / 4 := by
  have x : 0 < min (1 / 2) (e / p) := lt_min (by norm_num) (by positivity)
  refine (humidity_mono hr (by linarith) x.le (min_le_left _ _) le_rfl).trans_lt ?_
  rw [humidity, mul_one_div, div_lt_iff₀ (by linarith)]
  linarith

theorem saturationHumidity_mono (hr : 0 ≤ r) (hr' : r < 1) (hp : 0 < p) (he : 0 ≤ e) (h : e ≤ e') :
    saturationHumidity r p e ≤ saturationHumidity r p e' :=
  humidity_mono hr hr' (le_min (by norm_num) (by positivity)) (min_le_min_left _ (by gcongr)) (min_le_left _ _)

theorem saturationHumidity_anti (hr : 0 ≤ r) (hr' : r < 1) (hp : 0 < p) (he : 0 ≤ e) (h : p ≤ p') :
    saturationHumidity r p' e ≤ saturationHumidity r p e :=
  humidity_mono hr hr' (le_min (by norm_num) (div_nonneg he (hp.trans_le h).le)) (min_le_min_left _ (by gcongr))
    (min_le_left _ _)

/-! ### Vapour pressure -/

theorem growth_mono {c b : ℝ} (hc : 0 ≤ c) (hb : b ≤ 273.16) (hT : b < T) (h : T ≤ T') : growth c b T ≤ growth c b T' := by
  refine exp_le_exp.2 ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.2 hb)) (sub_nonneg.2 h)]

theorem overLiquid_pos (T : ℝ) : 0 < overLiquid T := exp_pos _

theorem overIce_pos (T : ℝ) : 0 < overIce T := exp_pos _

theorem overIce_le_overLiquid (hT : 146 ≤ T) (h : T ≤ 273.16) : overIce T ≤ overLiquid T := by
  refine exp_le_exp.2 ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 h)]

theorem liquidPart_mem (w T : ℝ) : 0 ≤ liquidPart w T ∧ liquidPart w T ≤ 1 :=
  ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩

theorem liquidPart_mono (hw : 0 ≤ w) (h : T ≤ T') : liquidPart w T ≤ liquidPart w T' := by
  have : 0 ≤ max (273.16 - w) (min 273.16 T) - (273.16 - w) := sub_nonneg.2 (le_max_left _ _)
  unfold liquidPart
  gcongr

theorem liquidPart_warm (hw : 0 < w) (h : 273.16 ≤ T) : liquidPart w T = 1 := by
  rw [liquidPart, min_eq_left h, max_eq_right (by linarith), sub_sub_cancel, mul_one_div_cancel hw.ne']
  norm_num

theorem liquidPart_cold (hw : 0 ≤ w) (h : T ≤ 273.16 - w) : liquidPart w T = 0 := by
  rw [liquidPart, min_eq_right (h.trans (by linarith)), max_eq_left h]
  norm_num

theorem overMixed_pos (w T : ℝ) : 0 < overMixed w T := by
  have ⟨a, b⟩ := liquidPart_mem w T
  rcases a.eq_or_lt with a | a
  · simpa [overMixed, ← a] using overIce_pos T
  · exact add_pos_of_pos_of_nonneg (mul_pos a (overLiquid_pos T)) (mul_nonneg (by linarith) (overIce_pos T).le)

theorem overMixed_warm (hw : 0 < w) (h : 273.16 ≤ T) : overMixed w T = overLiquid T := by
  simp [overMixed, liquidPart_warm hw h]

/-- **The mixed vapour pressure does not decrease with temperature.** -/
theorem overMixed_mono (hw : 0 < w) (hT : 146 ≤ T) (h : T ≤ T') : overMixed w T ≤ overMixed w T' := by
  have l : overLiquid T ≤ overLiquid T' := growth_mono (by norm_num) (by norm_num) (by linarith) h
  have i : overIce T ≤ overIce T' := growth_mono (by norm_num) (by norm_num) (by linarith) h
  have ⟨a, b⟩ := liquidPart_mem w T'
  rcases le_total T 273.16 with c | c
  · rw [overMixed, overMixed]
    nlinarith [mul_nonneg (sub_nonneg.2 (liquidPart_mono hw.le h)) (sub_nonneg.2 (overIce_le_overLiquid hT c)),
      mul_nonneg a (sub_nonneg.2 l), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 i)]
  · rwa [overMixed_warm hw c, overMixed_warm hw (c.trans h)]

/-- **Saturation humidity does not decrease with temperature.** -/
theorem satur_mono (hw : 0 < w) (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < e₀) (hp : 0 < p) (hT : 146 ≤ T) (h : T ≤ T') :
    satur w r e₀ p T ≤ satur w r e₀ p T' :=
  saturationHumidity_mono hr hr' hp (mul_pos he (overMixed_pos w T)).le
    (mul_le_mul_of_nonneg_left (overMixed_mono hw hT h) he.le)

end Bjerknes.Physics

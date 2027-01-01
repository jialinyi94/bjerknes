module

public import Bjerknes.Physics.SupersaturationCheck

/-!
# The saturation adjustment of the cloud scheme

`CLOUD_SATADJ` (`arpifs/phys_ec/cloud_satadj.F90`, CY48R1.1) for one point, with the default options and without
stochastic perturbations. It runs before the cloud scheme. Lifting, radiation, turbulence and convection change
temperature and humidity, and with the temperature the humidity at saturation. The routine computes how much vapour
condenses because of this, or how much cloud evaporates, and then removes supersaturation (`SupersaturationCheck`).

* `rates_water`, `rates_heat`: **vapour that is lost becomes liquid or ice, and the warming is the heat that this
  releases**, whatever the amounts are, with constant latent heats and heat capacity.
* `liquid_nonneg`, `ice_nonneg`: **no more liquid or ice evaporates than there is.** So neither becomes negative if it
  was not before.
* `liquidRate_eq`, `iceRate_eq`: the routine ends with lines that remove negative liquid and ice. In exact arithmetic
  they then do nothing.
* `condensation_le`: before the check for supersaturation, no more vapour condenses than in air that is saturated
  everywhere.
* `vapour_nonneg`: if there is at least half as much vapour as would condense in such air, it does not become negative.
  **Without a condition it can**: new cloud in clear air is computed from the humidity before the step, not from what is
  left after all that was added so far. `BjerknesTest/SaturationAdjustment.lean` has an example without any vapour left.
* `area_mem`, `area_eq`: the cloudy area is between 0 and 1 afterwards, if it was before.

Where liquid, ice and vapour are concerned, the check for supersaturation must see air of at most 328 K (55 °C).
Everything is in exact arithmetic.

The forcing of temperature and humidity, `ZDTFORCE` and `ZDQFORCE`, is given, and so is the critical relative humidity,
which the program raises towards 1 near the surface. In the layers above `NCLDTOP` the program does nothing. Three
things in the program that change nothing are left out: a second test that `1 - a₀` is not below `ε`, a test whether
nothing condenses in clear air, and a loss of cloudy area by evaporation, which is set to zero.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

/-- The limits and small numbers of the routine. -/
structure Thresholds where
  /-- `ZEPSEC`. -/
  ε : ℝ
  /-- `RLMIN`, the smallest amount of cloud. -/
  lmin : ℝ
  /-- `RAMIN`, the smallest cloudy area. -/
  amin : ℝ
  /-- `ZRHC`, the relative humidity in clear air from which new cloud forms. -/
  critical : ℝ

/-- The state of the layer. -/
structure AdjustmentInput where
  /-- Temperature, humidity and cloudy area before the time step. -/
  (T₀ q₀ a₀ : ℝ)
  /-- The same after all that was added so far. The program puts the area between 0 and 1 first; `a` is that value. -/
  (T q a : ℝ)
  /-- Liquid and ice after all that was added so far. -/
  (l i : ℝ)
  /-- `ZDTFORCE` and `ZDQFORCE`, the changes that force condensation. -/
  (fT fq : ℝ)

namespace Layer

variable (c : Layer) (h : Thresholds) (x : AdjustmentInput)

/-- One step of Newton's method towards saturation, for temperature and humidity. -/
noncomputable def newton (y : ℝ × ℝ) : ℝ × ℝ :=
  let z := (y.2 - c.inCloud y.1) / c.correction y.1
  (y.1 + (liquidPart 23 y.1 * c.Lv + (1 - liquidPart 23 y.1) * c.Ls) * z, y.2 - z)

/-- `ZDQS`: how much the humidity of saturated air changes when condensation follows the forcing, by two steps of
Newton's method (`QSATMIXADJ`). Negative for condensation. -/
noncomputable def saturationChange : ℝ :=
  (c.newton (c.newton (max (x.T₀ + x.fT) 160, c.inCloud x.T₀ + x.fq))).2 - (c.inCloud x.T₀ + x.fq)

/-- `ZQE`: the humidity of the clear air, if that in cloud is at saturation. -/
noncomputable def clearHumidity : ℝ := max 0 ((x.q₀ - x.a₀ * c.inCloud x.T₀) / max h.ε (1 - x.a₀))

/-- Whether new cloud may form in clear air. -/
def Forms : Prop :=
  c.saturationChange x ≤ -h.lmin ∧ x.a₀ < 1 - h.ε ∧
    h.critical * c.inClear x.T₀ ≤ c.clearHumidity h x ∧ c.clearHumidity h x < c.inClear x.T₀

/-- `ZACOND` before the limit of small amounts: the area of the new cloud. -/
noncomputable def formingArea : ℝ :=
  min (-(1 - x.a₀) * c.saturationChange x / max (2 * (c.inClear x.T₀ - c.clearHumidity h x)) h.ε) (1 - x.a₀)

open Classical in
/-- `ZLCOND_ENV` before the limit of small amounts: what condenses in clear air. -/
noncomputable def forming : ℝ :=
  let y := -c.saturationChange x * (1 / 2) * c.formingArea h x
  max (if c.saturationChange x < -(2 * (c.inClear x.T₀ - c.clearHumidity h x) / max h.ε (1 - x.a₀))
    then min y ((x.a₀ - 1) * c.saturationChange x - c.inClear x.T₀ + x.q₀) else y) 0

open Classical in
/-- `ZLCOND_ENV`: what condenses in clear air. -/
noncomputable def newCondensation : ℝ :=
  if c.Forms h x ∧ h.lmin ≤ c.forming h x then c.forming h x else 0

open Classical in
/-- `ZACOND`: the area of the new cloud. -/
noncomputable def newArea : ℝ := if c.Forms h x ∧ h.lmin ≤ c.forming h x then c.formingArea h x else 0

/-- `ZLCOND_CLD` before the limit of small amounts: what condenses in the cloud that is there. -/
noncomputable def growing : ℝ :=
  x.a₀ * min (max (-c.saturationChange x) 0) (max ((x.q - c.inCloud x.T) / c.correction x.T) 0)

open Classical in
/-- `ZLCOND_CLD`: what condenses in the cloud that is there. -/
noncomputable def oldCondensation : ℝ :=
  if h.ε < x.a₀ ∧ c.saturationChange x ≤ -h.lmin ∧ h.lmin ≤ c.growing x then c.growing x else 0

open Classical in
/-- `ZLEVAP_CLD`: how much cloud evaporates. -/
noncomputable def evaporation : ℝ :=
  if 0 < c.saturationChange x ∧ 0 < x.l + x.i then min (x.a₀ * c.saturationChange x) (x.l + x.i) else 0

open Classical in
/-- `ZLEVAP_CLD_L`. Tiny amounts of cloud do not evaporate. -/
noncomputable def liquidEvaporation : ℝ :=
  if h.lmin < x.l + x.i then x.l / (x.l + x.i) * c.evaporation x else 0

open Classical in
/-- `ZLEVAP_CLD_I`. -/
noncomputable def iceEvaporation : ℝ :=
  if h.lmin < x.l + x.i then (1 - x.l / (x.l + x.i)) * c.evaporation x else 0

open Classical in
/-- The part of new cloud that is liquid, for the temperature `T`: all of it above -38 °C, `RTHOMO`. -/
noncomputable def liquidShare (T : ℝ) : ℝ := if 235.16 < T then 1 else 0

/-- The change of liquid before the check for supersaturation. -/
noncomputable def liquidBefore : ℝ :=
  liquidShare x.T₀ * (c.oldCondensation h x + c.newCondensation h x) - c.liquidEvaporation h x

/-- The change of ice before the check for supersaturation. -/
noncomputable def iceBefore : ℝ :=
  (1 - liquidShare x.T₀) * (c.oldCondensation h x + c.newCondensation h x) - c.iceEvaporation h x

/-- `ZT_UPD`: the temperature that the check for supersaturation sees. -/
noncomputable def checkedTemperature : ℝ := x.T + c.Lv * c.liquidBefore h x + c.Ls * c.iceBefore h x

/-- `ZQ_UPD`. -/
noncomputable def checkedHumidity : ℝ := x.q - c.liquidBefore h x - c.iceBefore h x

open Classical in
/-- The program takes at most 1 for the cloudy area, and 0 if it is tiny. -/
noncomputable def tidyArea (amin a : ℝ) : ℝ := if min a 1 < amin then 0 else min a 1

/-- `ZA_UPD`. -/
noncomputable def checkedArea : ℝ := tidyArea h.amin (x.a + c.newArea h x)

/-- `ZSUPSATL + ZSUPSATI`: what the check for supersaturation condenses. It raises the temperature to 160 K first. -/
noncomputable def excess : ℝ :=
  c.condensed h.ε (c.checkedHumidity h x) (c.checkedArea h x) (max (c.checkedTemperature h x) 160)

/-- The change of liquid. The routine divides the excess anew into liquid and ice. -/
noncomputable def liquidChange : ℝ :=
  c.liquidBefore h x + liquidShare (c.checkedTemperature h x) * c.excess h x

/-- The change of ice. -/
noncomputable def iceChange : ℝ :=
  c.iceBefore h x + (1 - liquidShare (c.checkedTemperature h x)) * c.excess h x

/-- The cloudy area after the routine. -/
noncomputable def areaAfter : ℝ :=
  tidyArea h.amin (x.a + c.newArea h x
    + c.newCloud h.ε (c.checkedHumidity h x) (c.checkedArea h x) (max (c.checkedTemperature h x) 160))

/-- `PTENDENCY_LOC_A`, for the time step `dt`. -/
noncomputable def areaRate (dt : ℝ) : ℝ := (c.areaAfter h x - x.a) * (1 / dt)

/-- `ZL_ADJ` at the end of the routine, if it is negative: the liquid that the rate so far leads to. -/
noncomputable def negativeLiquid (dt : ℝ) : ℝ := min (x.l + c.liquidChange h x * (1 / dt) * dt) 0

/-- `ZI_ADJ` in the same place. -/
noncomputable def negativeIce (dt : ℝ) : ℝ := min (x.i + c.iceChange h x * (1 / dt) * dt) 0

/-- `PTENDENCY_LOC_L`. The program takes the negative amount from the rate. -/
noncomputable def liquidRate (dt : ℝ) : ℝ := c.liquidChange h x * (1 / dt) - c.negativeLiquid h x dt

/-- `PTENDENCY_LOC_I`. -/
noncomputable def iceRate (dt : ℝ) : ℝ := c.iceChange h x * (1 / dt) - c.negativeIce h x dt

/-- `PTENDENCY_LOC_Q`. -/
noncomputable def vapourRate (dt : ℝ) : ℝ :=
  -(c.liquidChange h x + c.iceChange h x) * (1 / dt) + c.negativeLiquid h x dt + c.negativeIce h x dt

/-- `PTENDENCY_LOC_T`. -/
noncomputable def heatRate (dt : ℝ) : ℝ :=
  c.Lv * c.liquidChange h x * (1 / dt) + c.Ls * c.iceChange h x * (1 / dt) - c.Lv * c.negativeLiquid h x dt
    - c.Ls * c.negativeIce h x dt

/-- **No water is lost.** -/
theorem rates_water (dt : ℝ) : c.vapourRate h x dt + c.liquidRate h x dt + c.iceRate h x dt = 0 := by
  rw [vapourRate, liquidRate, iceRate]
  ring

/-- **The warming is the heat that the change of vapour into liquid and ice releases.** -/
theorem rates_heat (dt : ℝ) :
    c.heatRate h x dt = c.Lv * c.liquidRate h x dt + c.Ls * c.iceRate h x dt := by
  rw [heatRate, liquidRate, iceRate]
  ring

/-- What we assume of the small numbers. -/
structure _root_.Bjerknes.Physics.Thresholds.Valid (h : Thresholds) : Prop where
  ε_pos : 0 < h.ε
  lmin_pos : 0 < h.lmin
  amin_pos : 0 < h.amin

/-- What we assume of the state: the cloudy area is between 0 and 1, and liquid and ice are not negative. -/
structure _root_.Bjerknes.Physics.AdjustmentInput.Valid (x : AdjustmentInput) : Prop where
  a₀_nonneg : 0 ≤ x.a₀
  a₀_le : x.a₀ ≤ 1
  a_nonneg : 0 ≤ x.a
  a_le : x.a ≤ 1
  l_nonneg : 0 ≤ x.l
  i_nonneg : 0 ≤ x.i

variable {c h x}

theorem liquidShare_mem (T : ℝ) : 0 ≤ liquidShare T ∧ liquidShare T ≤ 1 := by
  rw [liquidShare]
  split_ifs <;> norm_num

theorem newCondensation_nonneg : 0 ≤ c.newCondensation h x := by
  rw [newCondensation]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem growing_nonneg (hx : x.Valid) : 0 ≤ c.growing x :=
  mul_nonneg hx.a₀_nonneg (le_min (le_max_right _ _) (le_max_right _ _))

theorem oldCondensation_nonneg (hx : x.Valid) : 0 ≤ c.oldCondensation h x := by
  rw [oldCondensation]
  split_ifs
  · exact growing_nonneg hx
  · exact le_rfl

theorem evaporation_mem (hx : x.Valid) : 0 ≤ c.evaporation x ∧ c.evaporation x ≤ x.l + x.i := by
  have := hx.l_nonneg
  have := hx.i_nonneg
  rw [evaporation]
  split_ifs with k
  · exact ⟨le_min (mul_nonneg hx.a₀_nonneg k.1.le) k.2.le, min_le_right _ _⟩
  · exact ⟨le_rfl, by linarith⟩

theorem liquidEvaporation_le (hh : h.Valid) (hx : x.Valid) : c.liquidEvaporation h x ≤ x.l := by
  rw [liquidEvaporation]
  split_ifs with k
  · have s : 0 < x.l + x.i := hh.lmin_pos.trans k
    calc x.l / (x.l + x.i) * c.evaporation x ≤ x.l / (x.l + x.i) * (x.l + x.i) :=
          mul_le_mul_of_nonneg_left (evaporation_mem hx).2 (div_nonneg hx.l_nonneg s.le)
      _ = x.l := div_mul_cancel₀ _ s.ne'
  · exact hx.l_nonneg

theorem iceEvaporation_le (hh : h.Valid) (hx : x.Valid) : c.iceEvaporation h x ≤ x.i := by
  rw [iceEvaporation]
  split_ifs with k
  · have s : 0 < x.l + x.i := hh.lmin_pos.trans k
    have e : 1 - x.l / (x.l + x.i) = x.i / (x.l + x.i) := by
      field_simp
      ring
    rw [e]
    calc x.i / (x.l + x.i) * c.evaporation x ≤ x.i / (x.l + x.i) * (x.l + x.i) :=
          mul_le_mul_of_nonneg_left (evaporation_mem hx).2 (div_nonneg hx.i_nonneg s.le)
      _ = x.i := div_mul_cancel₀ _ s.ne'
  · exact hx.i_nonneg

theorem newArea_mem (hh : h.Valid) (hx : x.Valid) : 0 ≤ c.newArea h x ∧ c.newArea h x ≤ 1 - x.a₀ := by
  have a := hx.a₀_le
  rw [newArea]
  split_ifs with k
  · refine ⟨le_min (div_nonneg ?_ (hh.ε_pos.le.trans (le_max_right _ _))) (by linarith), min_le_right _ _⟩
    have := k.1.1
    have := hh.lmin_pos
    nlinarith
  · exact ⟨le_rfl, by linarith⟩

theorem tidyArea_mem {amin a : ℝ} (hm : 0 < amin) : 0 ≤ tidyArea amin a ∧ tidyArea amin a ≤ 1 := by
  rw [tidyArea]
  split_ifs with k
  · norm_num
  · exact ⟨hm.le.trans (not_lt.1 k), min_le_right _ _⟩

/-- **The cloudy area is between 0 and 1 afterwards.** -/
theorem area_mem (hh : h.Valid) : 0 ≤ c.areaAfter h x ∧ c.areaAfter h x ≤ 1 := tidyArea_mem hh.amin_pos

/-- The rate of the cloudy area leads to `areaAfter`. -/
theorem area_eq {dt : ℝ} (ht : dt ≠ 0) : x.a + c.areaRate h x dt * dt = c.areaAfter h x := by
  rw [areaRate, mul_assoc, one_div_mul_cancel ht]
  ring

/-- **No more vapour condenses than if the whole area were cloudy**, before the check for supersaturation. -/
theorem condensation_le (hh : h.Valid) (hx : x.Valid) :
    c.oldCondensation h x + c.newCondensation h x ≤ max (-c.saturationChange x) 0 := by
  have a0 := hx.a₀_nonneg
  have a1 := hx.a₀_le
  have m := le_max_left (-c.saturationChange x) 0
  have m0 := le_max_right (-c.saturationChange x) 0
  have old : c.oldCondensation h x ≤ x.a₀ * max (-c.saturationChange x) 0 := by
    rw [oldCondensation]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) a0
    · positivity
  have new : c.newCondensation h x ≤ (1 - x.a₀) * max (-c.saturationChange x) 0 := by
    rw [newCondensation]
    split_ifs with k
    · have s : 0 ≤ -c.saturationChange x := by linarith [k.1.1, hh.lmin_pos]
      have y : -c.saturationChange x * (1 / 2) * c.formingArea h x ≤ (1 - x.a₀) * max (-c.saturationChange x) 0 := by
        have f : c.formingArea h x ≤ 1 - x.a₀ := min_le_right _ _
        rw [max_eq_left s]
        nlinarith [mul_le_mul_of_nonneg_left f s, mul_nonneg s (sub_nonneg.2 a1)]
      rw [forming]
      refine max_le ?_ (mul_nonneg (by linarith) m0)
      split_ifs
      · exact (min_le_left _ _).trans y
      · exact y
    · exact mul_nonneg (by linarith) m0
  linarith

/-- The check for supersaturation only condenses. -/
theorem excess_nonneg (hc : c.Valid) (hh : h.Valid) (hT : c.checkedTemperature h x ≤ 328) : 0 ≤ c.excess h x :=
  condensed_nonneg hc hh.ε_pos.le (le_max_right _ _) (max_le hT (by norm_num)) (tidyArea_mem hh.amin_pos).2

/-- **Liquid does not become negative.** -/
theorem liquid_nonneg (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hT : c.checkedTemperature h x ≤ 328) :
    0 ≤ x.l + c.liquidChange h x := by
  have := mul_nonneg (liquidShare_mem x.T₀).1 (add_nonneg (oldCondensation_nonneg (c := c) (h := h) hx)
    (newCondensation_nonneg (c := c) (h := h) (x := x)))
  have := mul_nonneg (liquidShare_mem (c.checkedTemperature h x)).1 (excess_nonneg hc hh hT)
  have := liquidEvaporation_le (c := c) hh hx
  rw [liquidChange, liquidBefore]
  linarith

/-- **Ice does not become negative.** -/
theorem ice_nonneg (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hT : c.checkedTemperature h x ≤ 328) :
    0 ≤ x.i + c.iceChange h x := by
  have := mul_nonneg (sub_nonneg.2 (liquidShare_mem x.T₀).2) (add_nonneg (oldCondensation_nonneg (c := c) (h := h) hx)
    (newCondensation_nonneg (c := c) (h := h) (x := x)))
  have := mul_nonneg (sub_nonneg.2 (liquidShare_mem (c.checkedTemperature h x)).2) (excess_nonneg hc hh hT)
  have := iceEvaporation_le (c := c) hh hx
  rw [iceChange, iceBefore]
  linarith

/-- Before the check for supersaturation, at most the vapour that there is condenses in the cloud that is there, and in
clear air at most half of what would condense in saturated air. -/
theorem condensation_le_vapour (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hq : 0 ≤ x.q) :
    c.oldCondensation h x + c.newCondensation h x
      ≤ x.a₀ * x.q + (1 - x.a₀) * (max (-c.saturationChange x) 0 / 2) := by
  have a0 := hx.a₀_nonneg
  have a1 := hx.a₀_le
  have m0 := le_max_right (-c.saturationChange x) 0
  have old : c.oldCondensation h x ≤ x.a₀ * x.q := by
    rw [oldCondensation]
    split_ifs
    · refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (max_le ?_ hq)) a0
      have k := one_le_correction (T := x.T) hc
      have s := inCloud_pos (T := x.T) hc
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · positivity
  have new : c.newCondensation h x ≤ (1 - x.a₀) * (max (-c.saturationChange x) 0 / 2) := by
    rw [newCondensation]
    split_ifs with k
    · have s : 0 ≤ -c.saturationChange x := by linarith [k.1.1, hh.lmin_pos]
      have y : -c.saturationChange x * (1 / 2) * c.formingArea h x
          ≤ (1 - x.a₀) * (max (-c.saturationChange x) 0 / 2) := by
        have f : c.formingArea h x ≤ 1 - x.a₀ := min_le_right _ _
        rw [max_eq_left s]
        nlinarith [mul_le_mul_of_nonneg_left f s]
      rw [forming]
      refine max_le ?_ (mul_nonneg (by linarith) (by linarith))
      split_ifs
      · exact (min_le_left _ _).trans y
      · exact y
    · exact mul_nonneg (by linarith) (by linarith)
  linarith

/-- **Vapour does not become negative** if it is at least half of what would condense in air that is saturated
everywhere. -/
theorem vapour_nonneg (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hT : c.checkedTemperature h x ≤ 328)
    (hq : 0 ≤ x.q) (hq' : -c.saturationChange x ≤ 2 * x.q) : 0 ≤ x.q - c.liquidChange h x - c.iceChange h x := by
  have ev := (evaporation_mem (c := c) hx).1
  have el : 0 ≤ c.liquidEvaporation h x + c.iceEvaporation h x := by
    rw [liquidEvaporation, iceEvaporation]
    split_ifs
    · linarith
    · norm_num
  have q0 : 0 ≤ c.checkedHumidity h x := by
    have := condensation_le_vapour (c := c) hc hh hx hq
    have m : max (-c.saturationChange x) 0 / 2 ≤ x.q := by linarith [max_le hq' (by linarith : (0:ℝ) ≤ 2 * x.q)]
    have := mul_le_mul_of_nonneg_left m (sub_nonneg.2 hx.a₀_le)
    rw [checkedHumidity, liquidBefore, iceBefore]
    linarith
  have a1 : c.checkedArea h x ≤ 1 := (tidyArea_mem hh.amin_pos).2
  have t0 : 160 ≤ max (c.checkedTemperature h x) 160 := le_max_right _ _
  have t1 : max (c.checkedTemperature h x) 160 ≤ 328 := max_le hT (by norm_num)
  have b := bound_pos hc t0 t1 (newCloud_mem (ε := h.ε) (q := c.checkedHumidity h x)
    (T := max (c.checkedTemperature h x) 160) hc a1).2
  have := (le_min q0 b.le).trans (condensed_le hc hh.ε_pos.le t0 t1 a1)
  rw [liquidChange, iceChange, excess]
  rw [checkedHumidity] at this ⊢
  linarith

/-- **So the lines that remove negative liquid do nothing.** -/
theorem liquidRate_eq (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hT : c.checkedTemperature h x ≤ 328) {dt : ℝ}
    (ht : dt ≠ 0) : c.liquidRate h x dt = c.liquidChange h x * (1 / dt) := by
  rw [liquidRate, negativeLiquid, mul_assoc, one_div_mul_cancel ht, mul_one,
    min_eq_right (liquid_nonneg hc hh hx hT), sub_zero]

/-- The same for ice. -/
theorem iceRate_eq (hc : c.Valid) (hh : h.Valid) (hx : x.Valid) (hT : c.checkedTemperature h x ≤ 328) {dt : ℝ}
    (ht : dt ≠ 0) : c.iceRate h x dt = c.iceChange h x * (1 / dt) := by
  rw [iceRate, negativeIce, mul_assoc, one_div_mul_cancel ht, mul_one,
    min_eq_right (ice_nonneg hc hh hx hT), sub_zero]

end Layer

end Bjerknes.Physics

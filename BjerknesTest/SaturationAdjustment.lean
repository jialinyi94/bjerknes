module

import Bjerknes.Physics.SaturationAdjustment

/-!
# Examples for the saturation adjustment
-/

open Bjerknes.Physics

namespace BjerknesTest.SaturationAdjustment

/-- Ordinary values: a pressure of 80 kPa and a time step of an hour. -/
noncomputable def layer : Layer where
  r := 0.608
  e₀ := 380
  p := 80000
  Lv := 2490
  Ls := 2820
  s := 1 / 3

theorem layer_valid : layer.Valid := by constructor <;> norm_num [layer]

/-- The numbers of `sucldp.F90` and, for `ε`, of `cloud_satadj.F90`. -/
noncomputable def limits : Thresholds where
  ε := 1e-14
  lmin := 1e-8
  amin := 1e-8
  critical := 0.8

theorem limits_valid : limits.Valid := by constructor <;> norm_num [limits]

/-- Air at 280 K, half covered by cloud with more liquid than ice. The dynamics has brought vapour. Nothing else forces
condensation, so only the check for supersaturation has work. -/
noncomputable def state : AdjustmentInput where
  T₀ := 280
  q₀ := 0.008
  a₀ := 1 / 2
  T := 280
  q := 0.02
  a := 1 / 2
  l := 1e-4
  i := 1e-5
  fT := 0
  fq := 0

theorem state_valid : state.Valid := by constructor <;> norm_num [state]

theorem unforced : layer.saturationChange state = 0 := by
  simp [Layer.saturationChange, Layer.newton, state, show max (280 : ℝ) 160 = 280 by norm_num]

theorem temperature : layer.checkedTemperature limits state = 280 := by
  have l : ¬(0 : ℝ) ≤ -1e-8 := by norm_num
  simp [Layer.checkedTemperature, Layer.liquidBefore, Layer.iceBefore, Layer.oldCondensation, Layer.newCondensation,
    Layer.liquidEvaporation, Layer.iceEvaporation, Layer.evaporation, Layer.Forms, unforced, limits, l]
  norm_num [state]

/-- **All hypotheses hold together.** -/
example : 0 ≤ state.l + layer.liquidChange limits state ∧ 0 ≤ state.i + layer.iceChange limits state ∧
    0 ≤ state.q - layer.liquidChange limits state - layer.iceChange limits state := by
  have t : layer.checkedTemperature limits state ≤ 328 := by rw [temperature]; norm_num
  exact ⟨Layer.liquid_nonneg layer_valid limits_valid state_valid t,
    Layer.ice_nonneg layer_valid limits_valid state_valid t,
    Layer.vapour_nonneg layer_valid limits_valid state_valid t (by norm_num [state])
      (by rw [unforced]; norm_num [state])⟩

/-! ### Air without vapour

Clear air at 0 °C that had nearly the humidity of saturation before the step. Since then it has lost all vapour, but
convection or turbulence still force condensation. -/

noncomputable def dry : AdjustmentInput where
  T₀ := 273.16
  q₀ := 0.0045
  a₀ := 0
  T := 273.16
  q := 0
  a := 0
  l := 0
  i := 0
  fT := 0
  fq := 0.004

theorem dry_valid : dry.Valid := by constructor <;> norm_num [dry]

section

open Layer

theorem overMixed_zero : overMixed 23 273.16 = 1 := by
  rw [overMixed_warm (by norm_num) le_rfl]; norm_num [overLiquid, growth]
theorem overLiquid_zero : overLiquid 273.16 = 1 := by norm_num [overLiquid, growth]
theorem overIce_zero : overIce 273.16 = 1 := by norm_num [overIce, growth]
theorem liquidPart_zero : liquidPart 23 273.16 = 1 := liquidPart_warm (by norm_num) le_rfl
theorem inCloud_zero : layer.inCloud 273.16 = humidity 0.608 0.00475 := by
  rw [inCloud, satur, saturationHumidity, overMixed_zero]; norm_num [layer]
theorem inClear_zero : layer.inClear 273.16 = humidity 0.608 0.00475 := by
  have : layer.koop 273.16 = 0.00475 := by
    simp only [koop, overPure, lt_irrefl, ite_false, overLiquid_zero, overIce_zero]; norm_num [layer]
  rw [inClear, inCloud_zero, this]; norm_num [layer]
theorem correction_zero : layer.correction 273.16
    = 1 + humidity 0.608 0.00475 * (1 / (1 - 0.608 * 0.00475)) * (17.502 * 2490 / 240.97) := by
  rw [correction, inCloud_zero, overMixed_zero, liquidPart_zero]; norm_num [layer]

theorem dry_change : 1e-3 ≤ -layer.saturationChange dry ∧ -layer.saturationChange dry ≤ 0.009 := by
  have n1 : layer.newton (273.16, layer.inCloud 273.16 + 0.004) =
      (273.16 + 2490 * (0.004 / layer.correction 273.16),
        layer.inCloud 273.16 + 0.004 - 0.004 / layer.correction 273.16) := by
    simp only [newton, liquidPart_zero]; norm_num [layer]
  have e : layer.saturationChange dry = (layer.newton (layer.newton (273.16, layer.inCloud 273.16 + 0.004))).2
      - (layer.inCloud 273.16 + 0.004) := by
    simp only [saturationChange, dry]; norm_num
  rw [e, n1]
  have z0 : (0.00214 : ℝ) ≤ 0.004 / layer.correction 273.16 := by rw [correction_zero]; norm_num [humidity]
  have z1 : 0.004 / layer.correction 273.16 ≤ 0.00215 := by rw [correction_zero]; norm_num [humidity]
  have s0 : (0.00476 : ℝ) ≤ layer.inCloud 273.16 := by rw [inCloud_zero]; norm_num [humidity]
  have s1 : layer.inCloud 273.16 ≤ 0.00477 := by rw [inCloud_zero]; norm_num [humidity]
  generalize 0.004 / layer.correction 273.16 = z at *
  generalize layer.inCloud 273.16 = s at *
  have m := satur_mono (w := 23) (r := layer.r) (e₀ := layer.e₀) (p := layer.p) (T := 273.16 + 2490 * z)
    (T' := 278.52) (by norm_num) layer_valid.r_nonneg layer_valid.r_lt layer_valid.e₀_pos layer_valid.p_pos
    (by linarith) (by linarith)
  have g : overMixed 23 278.52 ≤ 1.62 := by
    rw [overMixed_warm (by norm_num) (by norm_num), overLiquid, growth]
    have := Real.add_one_le_exp (-(17.502 * (278.52 - 273.16) / (278.52 - 32.19) : ℝ))
    rw [Real.exp_neg] at this
    have p := Real.exp_pos (17.502 * (278.52 - 273.16) / (278.52 - 32.19) : ℝ)
    have q : (1 / 1.62 : ℝ) ≤ (Real.exp (17.502 * (278.52 - 273.16) / (278.52 - 32.19)))⁻¹ :=
      le_trans (by norm_num) this
    rw [one_div] at q
    exact (inv_le_inv₀ (by norm_num) p).1 q
  have u : layer.inCloud (273.16 + 2490 * z) ≤ 0.00775 := by
    refine m.trans ?_
    rw [satur, saturationHumidity]
    refine (humidity_mono (y := 0.0077) layer_valid.r_nonneg layer_valid.r_lt ?_ ?_ (by norm_num)).trans
      (by norm_num [humidity, layer])
    · exact le_min (by norm_num)
        (div_nonneg (mul_nonneg layer_valid.e₀_pos.le (overMixed_pos _ _).le) layer_valid.p_pos.le)
    · refine (min_le_right _ _).trans ?_
      simp only [layer]
      rw [div_le_iff₀ (by norm_num)]; linarith
  have i0 := inCloud_pos (T := 273.16 + 2490 * z) layer_valid
  have k := one_le_correction (T := 273.16 + 2490 * z) layer_valid
  simp only [newton]
  generalize layer.inCloud (273.16 + 2490 * z) = w at *
  generalize layer.correction (273.16 + 2490 * z) = m' at *
  have a : -0.00114 ≤ (s + 0.004 - z - w) / m' := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have b : (s + 0.004 - z - w) / m' ≤ 0.0067 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

/-- **Without a condition on vapour the routine can make it negative.** -/
theorem vapour_negative : layer.checkedTemperature limits dry ≤ 328 ∧ 0 ≤ dry.q ∧
    dry.q - layer.liquidChange limits dry - layer.iceChange limits dry < 0 := by
  have ⟨d0, d1⟩ := dry_change
  have E : layer.clearHumidity limits dry = 0.0045 := by norm_num [clearHumidity, dry, limits]
  have s0 : (0.00476 : ℝ) ≤ layer.inClear 273.16 := by rw [inClear_zero]; norm_num [humidity]
  have s1 : layer.inClear 273.16 ≤ 0.00477 := by rw [inClear_zero]; norm_num [humidity]
  have t : dry.T₀ = 273.16 := rfl
  have a₀ : dry.a₀ = 0 := rfl
  have q₀ : dry.q₀ = 0.0045 := rfl
  have ar : layer.formingArea limits dry = 1 := by
    rw [formingArea, E, t, a₀]
    have : max (2 * (layer.inClear 273.16 - 0.0045)) limits.ε = 2 * (layer.inClear 273.16 - 0.0045) :=
      max_eq_left (by norm_num [limits]; linarith)
    rw [this]
    refine (min_eq_right ?_).trans (by norm_num)
    rw [le_div_iff₀ (by linarith)]; linarith
  have f : 4e-4 ≤ layer.forming limits dry := by
    rw [forming, ar, E, t, a₀, q₀]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs
    · exact le_min (by linarith) (by linarith)
    · linarith
  have F : layer.Forms limits dry := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [limits]; linarith
    · norm_num [limits, dry]
    · rw [E, t]; norm_num [limits]; linarith
    · rw [E, t]; linarith
  have n : layer.newCondensation limits dry = layer.forming limits dry :=
    ite_eq_left ⟨F, le_trans (by norm_num [limits]) f⟩
  have o : layer.oldCondensation limits dry = 0 := by
    rw [oldCondensation, a₀]; exact ite_eq_right fun k => absurd k.1 (by norm_num [limits])
  have le := condensation_le (c := layer) limits_valid dry_valid
  rw [max_eq_left (by linarith), o, n] at le
  have ev : layer.liquidEvaporation limits dry = 0 ∧ layer.iceEvaporation limits dry = 0 := by
    norm_num [liquidEvaporation, iceEvaporation, dry, limits]
  have sh : liquidShare dry.T₀ = 1 := by norm_num [liquidShare, dry]
  have T : layer.checkedTemperature limits dry ≤ 328 := by
    rw [checkedTemperature, liquidBefore, iceBefore, sh, ev.1, ev.2, o, n]
    norm_num [dry, layer] at *
    linarith
  refine ⟨T, le_rfl, ?_⟩
  have := excess_nonneg (x := dry) layer_valid limits_valid T
  rw [liquidChange, iceChange, liquidBefore, iceBefore, sh, ev.1, ev.2, o, n, show dry.q = 0 from rfl]
  linarith

end

end BjerknesTest.SaturationAdjustment

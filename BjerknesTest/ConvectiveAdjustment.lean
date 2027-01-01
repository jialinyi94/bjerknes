module

import Bjerknes.Physics.ConvectiveAdjustment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples for the adjustment to saturation in the draughts

Air at 273.16 K and 800 hPa. There the vapour pressure at saturation is known exactly.
-/

open Bjerknes.Physics Real

namespace BjerknesTest.ConvectiveAdjustment

/-- Ordinary values. The draughts do not use `s`. -/
noncomputable def layer : Layer where
  r := 0.608
  e₀ := 380
  p := 80000
  Lv := 2490
  Ls := 2820
  s := 0

theorem layer_valid : layer.Valid := by constructor <;> norm_num [layer]

/-- The updraught of shallow convection: all is liquid. -/
def allLiquid (_ : ℝ) : ℝ := 1

theorem overLiquid_zero : overLiquid 273.16 = 1 := by norm_num [overLiquid, growth]

theorem pressure : layer.e₀ * overLiquid 273.16 / layer.p = 0.00475 := by
  rw [overLiquid_zero]; norm_num [layer]

theorem saturated_zero : layer.saturated allLiquid 273.16 = humidity 0.608 0.00475 := by
  rw [Layer.saturated_liquid rfl (by rw [pressure]; norm_num), pressure]; rfl

theorem surplus_zero (q : ℝ) : layer.surplus allLiquid (273.16, q) = (q - humidity 0.608 0.00475) /
    (1 + humidity 0.608 0.00475 * (1 / (1 - 0.608 * 0.00475)) * (17.502 * 2490 / 240.97)) := by
  have h : layer.r = 0.608 := rfl
  rw [Layer.surplus, Layer.divisor, saturated_zero, Layer.slope]
  simp only [allLiquid, one_mul, sub_self, zero_mul, add_zero, pressure, h]
  rw [min_eq_right (by norm_num)]
  norm_num [layer]

/-- A step evaporates at most the humidity of saturated air. -/
theorem neg_le_surplus {y : ℝ × ℝ} (hq : 0 ≤ y.2) :
    -layer.saturated allLiquid y.1 ≤ layer.surplus allLiquid y := by
  have h := Layer.one_le_divisor (f := allLiquid) (T := y.1) layer_valid zero_le_one le_rfl
  have s : 0 ≤ layer.saturated allLiquid y.1 :=
    (saturationHumidity_pos layer_valid.r_lt layer_valid.p_pos (mul_pos layer_valid.e₀_pos
      (by simpa [allLiquid] using overLiquid_pos y.1))).le
  rw [Layer.surplus, le_div_iff₀ (by linarith)]
  nlinarith

theorem step_fst (y : ℝ × ℝ) : (layer.step allLiquid y).1 = y.1 + 2490 * layer.surplus allLiquid y := by
  simp [Layer.step, Layer.latent, allLiquid, layer]

/-- **Dry air of the downdraught: all hypotheses of `evaporate_mem` hold together.** Water evaporates. -/
example : (layer.evaporate allLiquid (273.16, 0.002)).1 ≤ 273.16 ∧
    0.002 ≤ (layer.evaporate allLiquid (273.16, 0.002)).2 ∧
    (layer.evaporate allLiquid (273.16, 0.002)).2 ≤
      layer.saturated allLiquid (layer.evaporate allLiquid (273.16, 0.002)).1 := by
  have z := surplus_zero 0.002
  have z0 : layer.surplus allLiquid (273.16, 0.002) ≤ 0 := by rw [z]; norm_num [humidity]
  have z1 : -0.003 ≤ layer.surplus allLiquid (273.16, 0.002) := by rw [z]; norm_num [humidity]
  have t := step_fst (273.16, 0.002)
  simp only at t
  have q : (layer.step allLiquid (273.16, 0.002)).2 = 0.002 - layer.surplus allLiquid (273.16, 0.002) := rfl
  have h1 : 200 ≤ (layer.step allLiquid (273.16, 0.002)).1 := by linarith
  have s := Layer.saturated_mono (f := allLiquid) (a := 200) layer_valid (by norm_num) (fun _ _ => rfl) h1
    (show (layer.step allLiquid (273.16, 0.002)).1 ≤ 273.16 by linarith)
  have b : layer.saturated allLiquid 273.16 ≤ 0.005 := by rw [saturated_zero]; norm_num [humidity]
  have n := neg_le_surplus (y := layer.step allLiquid (273.16, 0.002)) (by linarith)
  refine Layer.evaporate_mem (a := 200) (y := (273.16, 0.002)) layer_valid (by norm_num) (fun _ _ => rfl)
    (by norm_num) (by rw [pressure]; norm_num) h1 ?_ (by norm_num) ?_
  · rw [Layer.adjust, step_fst]
    linarith
  · rw [saturated_zero]; norm_num [humidity]

/-- **Moist air of the updraught: all hypotheses of `condense_mem` hold together.** Vapour condenses. -/
example : 273.16 ≤ (layer.condense allLiquid (273.16, 0.008)).1 ∧
    (layer.step allLiquid (273.16, 0.008)).2 ≤ (layer.condense allLiquid (273.16, 0.008)).2 ∧
    (layer.condense allLiquid (273.16, 0.008)).2 ≤ 0.008 ∧
    (layer.condense allLiquid (273.16, 0.008)).2 ≤
      layer.saturated allLiquid (layer.condense allLiquid (273.16, 0.008)).1 := by
  have z := surplus_zero 0.008
  have z0 : 0 ≤ layer.surplus allLiquid (273.16, 0.008) := by rw [z]; norm_num [humidity]
  have z1 : layer.surplus allLiquid (273.16, 0.008) ≤ 0.002 := by rw [z]; norm_num [humidity]
  have t := step_fst (273.16, 0.008)
  simp only at t
  have q : (layer.step allLiquid (273.16, 0.008)).2 = 0.008 - layer.surplus allLiquid (273.16, 0.008) := rfl
  have h1 : (layer.step allLiquid (273.16, 0.008)).1 ≤ 279 := by linarith
  have h0 : 273.16 ≤ (layer.step allLiquid (273.16, 0.008)).1 := by linarith
  have e : overLiquid 279 ≤ 2.72 := by
    refine (exp_le_exp.2 (show 17.502 * (279 - 273.16) / (279 - 32.19) ≤ (1 : ℝ) by norm_num)).trans ?_
    exact exp_one_lt_d9.le.trans (by norm_num)
  have p : layer.e₀ * overLiquid 279 / layer.p ≤ 0.013 := by
    rw [show layer.e₀ = 380 from rfl, show layer.p = 80000 from rfl, div_le_iff₀ (by norm_num)]
    linarith
  have s := Layer.saturated_mono (f := allLiquid) (a := 200) layer_valid (by norm_num) (fun _ _ => rfl) (by linarith) h1
  have b : layer.saturated allLiquid 279 ≤ 0.014 := by
    rw [Layer.saturated_liquid rfl (p.trans (by norm_num))]
    have x : 0 ≤ layer.e₀ * overLiquid 279 / layer.p :=
      div_nonneg (mul_pos layer_valid.e₀_pos (overLiquid_pos _)).le layer_valid.p_pos.le
    exact (humidity_mono layer_valid.r_nonneg layer_valid.r_lt x p (by norm_num)).trans
      (by norm_num [humidity, layer])
  have n := neg_le_surplus (y := layer.step allLiquid (273.16, 0.008)) (by linarith)
  refine Layer.condense_mem (a := 200) (y := (273.16, 0.008)) layer_valid (by norm_num) (fun _ _ => rfl)
    (by norm_num) (by linarith) ?_ ?_ ?_
  · rw [Layer.adjust, step_fst]
    linarith
  · exact (Layer.pressure_le layer_valid (by norm_num : (32.19 : ℝ) < 200) (by linarith) h1
      (p.trans (by norm_num)))
  · rw [saturated_zero]; norm_num [humidity]

/-- Above 0 °C the mix of the draughts is liquid, so the theorems apply to it with `a = 273.16`. -/
example : ∀ T, 273.16 ≤ T → liquidPart 38 T = 1 := fun _ => liquidPart_warm (by norm_num)

end BjerknesTest.ConvectiveAdjustment

module

import Bjerknes.Physics.HalfLevels
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples for the adjustment to saturation in the draughts, and for the air between the layers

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

/-- The main ascent of shallow convection: all is liquid. -/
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

/-- A step evaporates at most what is missing to saturation. -/
theorem min_le_surplus {f : ℝ → ℝ} {y : ℝ × ℝ} (h0 : 0 ≤ f y.1) (h1 : f y.1 ≤ 1) :
    min (y.2 - layer.saturated f y.1) 0 ≤ layer.surplus f y := by
  have h := Layer.one_le_divisor layer_valid h0 h1
  rw [Layer.surplus, le_div_iff₀ (by linarith)]
  rcases le_total (y.2 - layer.saturated f y.1) 0 with k | k
  · rw [min_eq_left k]; nlinarith
  · rw [min_eq_right k]; linarith

theorem step_fst (y : ℝ × ℝ) : (layer.step allLiquid y).1 = y.1 + 2490 * layer.surplus allLiquid y := by
  simp [Layer.step, Layer.latent, allLiquid, layer]

/-- A temperature, about 287.8 K, at which the vapour pressure is `exp 1` times that at 0 °C. -/
noncomputable def warm : ℝ := (17.502 * 273.16 - 32.19) / 16.502

theorem overLiquid_warm : overLiquid warm = exp 1 := by
  rw [overLiquid, growth]; congr 1; norm_num [warm]

/-- **Dry air of the downdraught, with the mix that the program uses: all hypotheses of `evaporate_mem` hold
together.** Water evaporates, and the air stays above 0 °C. -/
example : (layer.evaporate (liquidPart 38) (warm, 0.01)).1 ≤ warm ∧
    0.01 ≤ (layer.evaporate (liquidPart 38) (warm, 0.01)).2 ∧
    (layer.evaporate (liquidPart 38) (warm, 0.01)).2 ≤
      layer.saturated (liquidPart 38) (layer.evaporate (liquidPart 38) (warm, 0.01)).1 := by
  have hf : ∀ T, 273.16 ≤ T → liquidPart 38 T = 1 := fun _ => liquidPart_warm (by norm_num)
  have w0 : 287.7 ≤ warm := by norm_num [warm]
  have w1 : warm ≤ 287.8 := by norm_num [warm]
  have fw := hf warm (by linarith)
  have e0 := exp_one_gt_d9
  have e1 := exp_one_lt_d9
  have p0 : 0.0129 ≤ layer.e₀ * overLiquid warm / layer.p := by
    rw [overLiquid_warm, show layer.e₀ = 380 from rfl, show layer.p = 80000 from rfl, le_div_iff₀ (by norm_num)]
    linarith
  have p1 : layer.e₀ * overLiquid warm / layer.p ≤ 0.01292 := by
    rw [overLiquid_warm, show layer.e₀ = 380 from rfl, show layer.p = 80000 from rfl, div_le_iff₀ (by norm_num)]
    linarith
  have s0 : 0.01 ≤ layer.saturated (liquidPart 38) warm := by
    rw [Layer.saturated_liquid fw (p1.trans (by norm_num))]
    exact le_trans (by norm_num [humidity, layer]) (humidity_mono layer_valid.r_nonneg layer_valid.r_lt
      (by norm_num : (0 : ℝ) ≤ 0.0129) p0 (p1.trans (by norm_num)))
  have s1 : layer.saturated (liquidPart 38) warm ≤ 0.0131 := by
    rw [Layer.saturated_liquid fw (p1.trans (by norm_num))]
    exact (humidity_mono layer_valid.r_nonneg layer_valid.r_lt (le_trans (by norm_num) p0) p1 (by norm_num)).trans
      (by norm_num [humidity, layer])
  have z0 := Layer.surplus_nonpos (y := (warm, 0.01)) layer_valid (by rw [fw]; norm_num) fw.le s0
  have z1 := min_le_surplus (f := liquidPart 38) (y := (warm, 0.01)) (by rw [fw]; norm_num) fw.le
  rw [min_eq_left (by simp only; linarith)] at z1
  have t (y : ℝ × ℝ) (h : 273.16 ≤ y.1) :
      (layer.step (liquidPart 38) y).1 = y.1 + 2490 * layer.surplus (liquidPart 38) y := by
    simp [Layer.step, Layer.latent, hf _ h, layer]
  have t1 := t (warm, 0.01) (by simp only; linarith)
  have q : (layer.step (liquidPart 38) (warm, 0.01)).2 = 0.01 - layer.surplus (liquidPart 38) (warm, 0.01) := rfl
  simp only at t1 z1
  have h1 : 279 ≤ (layer.step (liquidPart 38) (warm, 0.01)).1 := by linarith
  have h1' : 273.16 ≤ (layer.step (liquidPart 38) (warm, 0.01)).1 := by linarith
  have s := Layer.saturated_mono (f := liquidPart 38) layer_valid (by norm_num : (32.19 : ℝ) < 273.16) hf h1'
    (show (layer.step (liquidPart 38) (warm, 0.01)).1 ≤ warm by linarith)
  have f1 := hf _ h1'
  have n := min_le_surplus (f := liquidPart 38) (y := layer.step (liquidPart 38) (warm, 0.01)) (by rw [f1]; norm_num)
    f1.le
  refine Layer.evaporate_mem (a := 273.16) (y := (warm, 0.01)) layer_valid (by norm_num) hf (by simp only; linarith)
    (p1.trans (by norm_num)) h1' ?_ (by simp only; linarith) s0
  rw [Layer.adjust, t _ h1', t1]
  have : -0.0031 - layer.surplus (liquidPart 38) (warm, 0.01) ≤
      layer.surplus (liquidPart 38) (layer.step (liquidPart 38) (warm, 0.01)) := by
    refine le_trans (le_min ?_ ?_) n <;> linarith
  linarith

/-- **Moist air of the updraught of shallow convection: all hypotheses of `condense_mem` hold together.**
Vapour condenses. -/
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
  have n := min_le_surplus (f := allLiquid) (y := layer.step allLiquid (273.16, 0.008)) zero_le_one le_rfl
  have n : -0.014 ≤ layer.surplus allLiquid (layer.step allLiquid (273.16, 0.008)) := by
    refine le_trans (le_min ?_ ?_) n <;> linarith
  refine Layer.condense_mem (a := 200) (y := (273.16, 0.008)) layer_valid (by norm_num) (fun _ _ => rfl)
    (by norm_num) (by linarith) ?_ ?_ ?_
  · rw [Layer.adjust, step_fst]
    linarith
  · exact (Layer.pressure_le layer_valid (by norm_num : (32.19 : ℝ) < 200) (by linarith) h1
      (p.trans (by norm_num)))
  · rw [saturated_zero]; norm_num [humidity]

/-- Air of a layer above, in which 4.5 g/kg of vapour is saturation, is brought to 273.16 K at the boundary. There it
can take up more vapour, so the humidity of 4 g/kg does not become negative. -/
theorem boundary_nonneg :
    0 ≤ min 0.004 0.0045 + ((layer.adjust allLiquid (273.16, 0.0045)).2 - 0.0045) := by
  have z := surplus_zero 0.0045
  have z0 : layer.surplus allLiquid (273.16, 0.0045) ≤ 0 := by rw [z]; norm_num [humidity]
  have z1 : -0.001 ≤ layer.surplus allLiquid (273.16, 0.0045) := by rw [z]; norm_num [humidity]
  have t := step_fst (273.16, 0.0045)
  have a : (layer.adjust allLiquid (273.16, 0.0045)).2 = 0.0045 - layer.surplus allLiquid (273.16, 0.0045) -
    layer.surplus allLiquid (layer.step allLiquid (273.16, 0.0045)) := rfl
  simp only at t
  have t0 : 200 ≤ (layer.step allLiquid (273.16, 0.0045)).1 := by linarith
  have t1 : (layer.step allLiquid (273.16, 0.0045)).1 ≤ 273.16 := by linarith
  have p : layer.e₀ * overLiquid 273.16 / layer.p ≤ 1 / 2 := by rw [pressure]; norm_num
  have n := Layer.surplus_nonpos (f := allLiquid) (y := layer.step allLiquid (273.16, 0.0045)) layer_valid
    zero_le_one le_rfl (Layer.step_le layer_valid rfl rfl (by norm_num) (by norm_num) (by linarith) (by linarith) p
      (Layer.pressure_le layer_valid (by norm_num : (32.19 : ℝ) < 200) t0 t1 p))
  rw [min_eq_left (by norm_num)]
  linarith

/-- **All hypotheses of `halfLevel_deficit` and `halfLevel_heat` hold together**: the air at the boundary lacks
0.5 g/kg, as the air above, and the adjustment keeps the sum of temperature and latent heat. -/
example :
    (layer.adjust allLiquid (273.16, 0.0045)).2 - (layer.halfLevel allLiquid 273.16 0.004 0.0045).2 = 0.0005 ∧
    (layer.halfLevel allLiquid 273.16 0.004 0.0045).1 + 2490 * (layer.halfLevel allLiquid 273.16 0.004 0.0045).2 =
      283.12 := by
  refine ⟨(Layer.halfLevel_deficit boundary_nonneg).trans (by norm_num),
    (Layer.halfLevel_heat boundary_nonneg rfl rfl).trans (by norm_num [layer])⟩

end BjerknesTest.ConvectiveAdjustment

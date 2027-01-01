module

import Bjerknes.Physics.SupersaturationCheck

/-!
# Examples for the removal of supersaturation
-/

open Bjerknes.Physics

namespace BjerknesTest.SupersaturationCheck

/-- Ordinary values: a pressure of 80 kPa and a time step of an hour. -/
noncomputable def layer : Layer where
  r := 0.608
  e₀ := 380
  p := 80000
  Lv := 2490
  Ls := 2820
  s := 1 / 3

theorem layer_valid : layer.Valid := by constructor <;> norm_num [layer]

/-- The hypotheses of the statements for all temperatures. -/
example : 0 ≤ layer.condensed 1e-14 0.01 (1 / 2) 260 :=
  Layer.condensed_nonneg layer_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : layer.inCloud 260 ≤ layer.inClear 260 :=
  Layer.satur_le_inClear layer_valid (by norm_num) (by norm_num)

/-- **The hypotheses of `check_warm` hold** for air at 280 K with 0.01 kg of vapour per kg, half covered by cloud: even if
all vapour condensed, the air would stay below 306 K. -/
example :
    0.01 + layer.addVapour 1e-14 0.01 (1 / 2) 280 ≤ layer.inCloud (280 + layer.addHeat 1e-14 0.01 (1 / 2) 280) := by
  have v := layer_valid
  have l := liquidPart_warm (w := 23) (T := 280) (by norm_num) (by norm_num)
  have c0 := Layer.condensed_nonneg (c := layer) (ε := 1e-14) (q := 0.01) (a := 1 / 2) (T := 280) v (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have c1 := Layer.condensed_le (c := layer) (ε := 1e-14) (q := 0.01) (a := 1 / 2) (T := 280) v (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have b := Layer.bound_pos (c := layer) (T := 280) v (by norm_num) (by norm_num)
    (Layer.newCloud_mem (ε := 1e-14) (q := 0.01) (a := 1 / 2) (T := 280) v (by norm_num)).2
  have c2 : layer.condensed 1e-14 0.01 (1 / 2) 280 ≤ 0.01 := by
    have := (lt_min (by norm_num : (0 : ℝ) < 0.01) b).trans_le c1
    linarith
  have h : layer.addHeat 1e-14 0.01 (1 / 2) 280 = 2490 * layer.condensed 1e-14 0.01 (1 / 2) 280 := by
    simp [Layer.addHeat, l, layer]
  exact Layer.check_warm v (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num [layer, humidity])

end BjerknesTest.SupersaturationCheck

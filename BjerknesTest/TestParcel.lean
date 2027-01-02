module

import Bjerknes.Physics.TestParcel

/-!
# Examples for the test parcel
-/

open Bjerknes.Physics Real

namespace BjerknesTest.TestParcel

/-- A parcel that is 0.2 K warmer and 0.1 g/kg moister than the air around is lighter. -/
example : 0 < parcelBuoyancy (9.8 : ℚ) 0.608 0 (300 + 0.2) (0.015 + 1e-4) 0 300 0.015 :=
  start_buoyant (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- In a layer of 200 m with its middle at 300 m, the number of the mixing is 0.287 for the parcel from the ground. -/
example : surfaceShare (1 : ℚ) 200 300 = 43 / 150 := by norm_num [surfaceShare]

/-- The mixed value lies between 16 g/kg and 12 g/kg. -/
example : (12 : ℚ) ≤ exchanged (43 / 150) 16 12 ∧ exchanged (43 / 150 : ℚ) 16 12 ≤ 16 := by
  have := exchanged_mem (m := (43 / 150 : ℚ)) (x := 16) (e := 12) (by norm_num) (by norm_num)
  rwa [min_eq_right (by norm_num), max_eq_left (by norm_num)] at this

example : (12 : ℚ) ≤ replaced (1 / 10) 16 12 ∧ replaced (1 / 10 : ℚ) 16 12 ≤ 16 := by
  have := replaced_mem (m := (1 / 10 : ℚ)) (x := 16) (e := 12) (by norm_num) (by norm_num)
  rwa [min_eq_right (by norm_num), max_eq_left (by norm_num)] at this

/-- With this number the parcel goes on without buoyancy. In a layer of 400 m with the same middle it does not. -/
example : 0 ≤ parcelEnergy (1 : ℚ) (surfaceShare 1 200 300) 0 200 ∧
    ¬ 0 ≤ parcelEnergy (1 : ℚ) (surfaceShare 1 400 300) 0 400 := by
  constructor
  · exact (parcelEnergy_nonneg_iff one_pos (by norm_num [surfaceShare])).2 (by norm_num [surfaceShare])
  · rw [parcelEnergy_nonneg_iff one_pos (by norm_num [surfaceShare])]; norm_num [surfaceShare]

/-- The departure level is the lowest level with a thick cloud, here level 4 of 6, although the cloud of level 3 is
thicker. -/
example : IsDeparture 6 2 (fun k => if k = 3 then (400 : ℚ) else if k = 4 then 250 else 50) 200 4 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun j h h' => ?_⟩
  obtain rfl : j = 5 := by omega
  norm_num

/-- Ordinary values. This part does not use the latent heats and `s`. -/
noncomputable def layer : Layer where
  r := 0.608
  e₀ := 380
  p := 80000
  Lv := 2490
  Ls := 2820
  s := 0

/-- All is liquid. -/
def allLiquid (_ : ℝ) : ℝ := 1

theorem overLiquid_zero : overLiquid 273.16 = 1 := by norm_num [overLiquid, growth]

theorem saturated_zero : layer.saturated allLiquid 273.16 = humidity 0.608 0.00475 := by
  rw [Layer.saturated_liquid rfl (by rw [overLiquid_zero]; norm_num [layer]), overLiquid_zero]
  norm_num [layer]

theorem slope_eq : layer.baseSlope allLiquid (2 / 7) 273.16 = 17.502 * 240.97 / 240.97 ^ 2 *
    (1 / (1 - 0.608 * 0.00475)) * humidity 0.608 0.00475 * (2 / 7 * 273.16 / 80000) := by
  rw [Layer.baseSlope, saturated_zero, Layer.relativeGrowth]
  simp only [allLiquid, sub_self, zero_mul, add_zero, one_mul, overLiquid_zero, layer]
  norm_num

theorem slope_pos : 0 < layer.baseSlope allLiquid (2 / 7) 273.16 := by
  rw [slope_eq]; norm_num [humidity]

/-- **All hypotheses hold together at 273.16 K and 800 hPa**, for a parcel with 4 g/kg: the estimate of the cloud base,
and the full slope. -/
example : layer.basePressure allLiquid (2 / 7) 273.16 0.004 ≤ 80000 ∧
    layer.saturated allLiquid 273.16 + layer.baseSlope allLiquid (2 / 7) 273.16 *
      (layer.basePressure allLiquid (2 / 7) 273.16 0.004 - 80000) = 0.004 ∧
    HasDerivAt (fun p => humidity 0.608 (380 * overLiquid (273.16 + 2 / 7 * 273.16 / 80000 * (p - 80000)) / p))
      (layer.baseSlope allLiquid (2 / 7) 273.16
        - 1 / (1 - 0.608 * (380 * overLiquid 273.16 / 80000)) * layer.saturated allLiquid 273.16 / 80000) 80000 :=
  ⟨Layer.basePressure_le slope_pos.le,
    Layer.basePressure_spec (by rw [saturated_zero]; norm_num [humidity]) slope_pos.ne',
    Layer.hasDerivAt_saturated (c := layer) rfl (by norm_num [layer]) (by norm_num)
      (by rw [overLiquid_zero]; norm_num [layer]) (by rw [overLiquid_zero]; norm_num [layer])⟩

/-- There the program's slope is about a fifth larger than the full one, so the estimated distance is shorter. -/
example : (layer.saturated allLiquid 273.16 - 0.004) / layer.baseSlope allLiquid (2 / 7) 273.16 ≤
    (layer.saturated allLiquid 273.16 - 0.004) / (layer.baseSlope allLiquid (2 / 7) 273.16
      - 1 / (1 - 0.608 * (380 * overLiquid 273.16 / 80000)) * layer.saturated allLiquid 273.16 / 80000) := by
  refine distance_le (by rw [saturated_zero]; norm_num [humidity]) ?_ ?_
  · rw [saturated_zero, overLiquid_zero]; norm_num [humidity]
  · rw [slope_eq, saturated_zero, overLiquid_zero]; norm_num [humidity]

end BjerknesTest.TestParcel

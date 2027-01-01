module

public import Bjerknes.Column.LayerCoefficients
public import Bjerknes.Column.TwoLevels

/-!
# Does pressure at a level lie inside its layer?

With finite differences the pressure of a layer lies between the pressures at its two sides. With
finite elements it is an integral over the whole column, whose weights can be negative, so this is
not automatic. This file settles the smallest case, two layers. Thickness means `DELP` after the
rescaling in setup.

* `twoLevel_pressure_lt`: for positive thicknesses the lower level has the higher pressure.
* `twoLevel_pressure_pos_iff`: pressure at the upper level is positive exactly when the ratio of the
  lower to the upper thickness is below 81129 / 10289, about 7.885.
* `twoLevel_pressure_lt_surface_iff`: pressure at the lower level is below surface pressure exactly
  when the ratio of the upper to the lower thickness is below 81499 / 10659, about 7.646.
* `twoLevel_pressure_negative`, `twoLevel_pressure_above_surface`: both can fail with positive
  thicknesses and level coefficients that `SUVV1` and `SUVERT` accept.

So a condition on the thicknesses is needed. This does not say that it fails on levels in use.
`vertical/reference.py` checks it on the code's own 19 and 31 levels, where neighbouring layers
differ much less.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Pressure at level `k` of two layers with thicknesses `dp` (`PRESF`); `k = 2` is the surface. -/
noncomputable def twoLevelPressure (dp : ℕ → ℝ) (k : ℕ) : ℝ :=
  integralOfDiff 2 twoLevelMatrix (fun _ => 2) dp k

variable {dp : ℕ → ℝ}

private theorem twoLevelPressure_zero :
    twoLevelPressure dp 0 = (81129 * dp 0 - 10289 * dp 1) / 141680 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

private theorem twoLevelPressure_one :
    twoLevelPressure dp 1 = (21717 * dp 0 + 8643 * dp 1) / 20240 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

private theorem twoLevelPressure_two :
    twoLevelPressure dp 2 = (1767 * dp 0 + 1775 * dp 1) / 1771 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

/-- Pressure increases from the upper to the lower level. -/
theorem twoLevel_pressure_lt (h0 : 0 < dp 0) (h1 : 0 < dp 1) :
    twoLevelPressure dp 0 < twoLevelPressure dp 1 := by
  rw [twoLevelPressure_zero, twoLevelPressure_one]
  linarith

/-- **When pressure at the upper level is positive.** -/
theorem twoLevel_pressure_pos_iff :
    0 < twoLevelPressure dp 0 ↔ 10289 * dp 1 < 81129 * dp 0 := by
  rw [twoLevelPressure_zero]
  constructor <;> intro h <;> linarith

/-- **When pressure at the lower level is below surface pressure.** -/
theorem twoLevel_pressure_lt_surface_iff :
    twoLevelPressure dp 1 < twoLevelPressure dp 2 ↔ 10659 * dp 0 < 81499 * dp 1 := by
  rw [twoLevelPressure_one, twoLevelPressure_two]
  constructor <;> intro h <;> linarith

/-- **Pressure at a level can be negative.** The half levels have `A = 0, 1000, 0` Pa and
`B = 0, 0, 1`, so the upper layer is 10 hPa thick. After the rescaling both thicknesses are positive
and integrate to the surface pressure, 1013.25 hPa; pressure at the upper level is negative. `SUSTA`,
which runs after `SUVERT`, takes the logarithm of this pressure. -/
theorem twoLevel_pressure_negative :
    let r : ℕ → ℝ := fun _ => 2
    let b := adjustedB 2 twoLevelMatrix r fun i => if i = 0 then 0 else 1
    let a := adjustedA 2 twoLevelMatrix r 101325 (fun i => if i = 0 then 1000 else -1000) b
    let dp := thickness a b 101325
    0 < dp 0 ∧ 0 < dp 1 ∧ twoLevelPressure dp 2 = 101325 ∧ twoLevelPressure dp 0 < 0 := by
  intro r b a dp
  rw [twoLevelPressure_zero, twoLevelPressure_two]
  norm_num [dp, a, b, r, thickness, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
    integralAbove, sum_range_succ, twoLevelMatrix]

/-- **Pressure at a level can exceed surface pressure**, with all pressures positive. The half levels
have `A = 0` and `B = 0, 9/10, 1`. -/
theorem twoLevel_pressure_above_surface :
    let r : ℕ → ℝ := fun _ => 2
    let b := adjustedB 2 twoLevelMatrix r fun i => if i = 0 then 9 / 10 else 1 / 10
    let a := adjustedA 2 twoLevelMatrix r 101325 (fun _ => 0) b
    let dp := thickness a b 101325
    0 < dp 0 ∧ 0 < dp 1 ∧ 0 < twoLevelPressure dp 0 ∧ twoLevelPressure dp 2 = 101325 ∧
      101325 < twoLevelPressure dp 1 := by
  intro r b a dp
  rw [twoLevelPressure_zero, twoLevelPressure_one, twoLevelPressure_two]
  norm_num [dp, a, b, r, thickness, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
    integralAbove, sum_range_succ, twoLevelMatrix]

end Bjerknes.Column

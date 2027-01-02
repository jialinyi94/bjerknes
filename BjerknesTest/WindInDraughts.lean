module

import Bjerknes.Physics.WindInDraughts
import Mathlib.Tactic.NormNum

/-!
# Examples for the wind in the draughts
-/

namespace Bjerknes.Physics

/-- The updraught grows from 0.10 to 0.12 kg m⁻² s⁻¹, and 0.01 leaves. The wind in it was 5 m/s, and it is 20 around. -/
example : min 5 20 ≤ draughtWind (1 / 10 : ℚ) (3 / 25) (detrainment (1 / 10) (3 / 25) (1 / 100)) 5 20 ∧
    draughtWind (1 / 10 : ℚ) (3 / 25) (detrainment (1 / 10) (3 / 25) (1 / 100)) 5 20 ≤ max 5 20 :=
  draughtWind_mem (by norm_num) (by norm_num)

example : draughtWind (1 / 10 : ℚ) (3 / 25) (detrainment (1 / 10) (3 / 25) (1 / 100)) 5 20 = 35 / 4 := by
  norm_num [draughtWind, detrainment, entrainment]

/-- Here more air would have to leave than the program had: the correction lets no air enter. -/
example : entrainment (1 / 10 : ℚ) (1 / 20) (detrainment (1 / 10) (1 / 20) (1 / 100)) = 0 := by
  rw [entrainment_detrainment]; norm_num [entrainment]

example : 1 / 10 * (windBelow (1 / 10 : ℚ) (1 / 2) (1 / 4) 8 - 8) = 1 / 2 * (1 / 4) := flux_windBelow (by norm_num)

/-- The change of the wind depends on the frame of reference: 1 m/s against the 5 m/s that are added everywhere. -/
example : windSlowed (-1 + 5 : ℚ) - 5 ≠ windSlowed (-1) := by norm_num [windSlowed, abs_of_nonneg, abs_of_nonpos]

private def limits : ℕ → ℚ := fun _ => 1 / 2
private def fluxes : ℕ → ℚ := fun k => if k = 1 then 1 else 1 / 5

example : ∀ k < 3, fluxes k * momentumScale limits fluxes 3 ≤ limits k := fun k hk =>
  momentumScale_le hk (by norm_num [limits]) (by unfold fluxes; split_ifs <;> norm_num)

example : momentumScale limits fluxes 3 = 1 / 2 := by norm_num [momentumScale, limits, fluxes]

end Bjerknes.Physics

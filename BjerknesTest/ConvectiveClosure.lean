module

import Bjerknes.Physics.ConvectiveClosure
import Mathlib.Tactic.NormNum

/-!
# Examples for the strength of the convection
-/

namespace Bjerknes.Physics

/-- A first guess of 0.1 kg m⁻² s⁻¹, two levels with warmer air above, and a CAPE of 1000 Pa for one hour. -/
example : warming 10 (fun _ => (1 / 10 : ℚ)) (fun k => deepFlux 1000 (1 / 10) (warming 10 (fun _ => 1 / 10)
    (fun _ => 1 / 10) 3 5) 3600 / (1 / 10) * (fun _ => 1 / 10) k) 3 5 * 3600 = 1000 := by
  have h : warming 10 (fun _ => (1 / 10 : ℚ)) (fun _ => 1 / 10) 3 5 = 1 / 5 := by
    rw [warming, Finset.sum_const, Nat.card_Ioc]; norm_num
  exact deep_closure (by norm_num) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)

/-- The layer below the cloud receives 150 W/m². Three tenths of the updraught come down again. -/
example : 10 * (shallowFlux 10 1500 (300000 - 3 / 10 * 290000 - (1 - 3 / 10) * 292000) * 300000
    - 3 / 10 * shallowFlux 10 1500 (300000 - 3 / 10 * 290000 - (1 - 3 / 10) * 292000) * 290000
    - (shallowFlux 10 1500 (300000 - 3 / 10 * 290000 - (1 - 3 / 10) * 292000)
      - 3 / 10 * shallowFlux 10 1500 (300000 - 3 / 10 * 290000 - (1 - 3 / 10) * 292000)) * 292000) = (1500 : ℚ) :=
  shallow_closure (by norm_num) (by norm_num) rfl

/-- The second of three levels limits the mass flux. -/
private def limits : ℕ → ℚ := fun k => if k = 2 then 2 else 1
private def fluxes : ℕ → ℚ := fun k => if k = 0 then 1 / 20 else if k = 1 then 1 / 5 else 1 / 10

example : finalScale 10 limits fluxes 3 = 5 := by norm_num [finalScale, limited, limits, fluxes]

example : ∀ k < 3, fluxes k * finalScale 10 limits fluxes 3 ≤ limits k := fun k hk =>
  finalScale_le (by norm_num) hk (by unfold fluxes; split_ifs <;> norm_num)
    (by unfold fluxes limits; split_ifs <;> norm_num)

example : finalScale 10 limits fluxes 3 = 10 ∨ ∃ k < 3, 0 < fluxes k ∧ fluxes k * finalScale 10 limits fluxes 3 = limits k :=
  finalScale_eq_or (by norm_num) 3 (fun k _ => by unfold fluxes; split_ifs <;> norm_num)
    (fun k _ => by unfold fluxes limits; split_ifs <;> norm_num)

example : 1 ≤ gridFactor 1000 := one_le_gridFactor (by norm_num)

end Bjerknes.Physics

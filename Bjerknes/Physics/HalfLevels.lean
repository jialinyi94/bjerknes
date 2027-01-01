module

public import Bjerknes.Physics.ConvectiveAdjustment
import Mathlib.Tactic.Linarith

/-!
# The air between the layers in the convection scheme

The draughts go from one boundary between layers to the next, so `CUININ` (`arpifs/phys_ec/cuinin.F90`, CY48R1.1)
estimates the temperature and the humidity there.

* `broughtTo`: air of the layer above or below is brought to the boundary without exchange of heat. The program takes
  the one with the larger dry static energy, so before the adjustment the dry static energy at the boundary is not less
  than in either layer (`le_broughtTo`).
* `halfLevel`: air with this temperature and with the humidity at saturation in the layer above is adjusted to
  saturation at the boundary. The humidity changes as much as in this adjustment. Supersaturation in the layer above
  is left out.
* `halfLevel_deficit`: **the air at the boundary lacks as much to the adjusted humidity as the air of the layer above
  lacks to saturation**, or nothing if that air is supersaturated. The adjusted humidity is about that at saturation.
* `halfLevel_heat`: **where all is liquid, the adjustment keeps temperature plus latent heat.** So the moist static
  energy at the boundary is that of the layer above, if that layer has the larger dry static energy and is not
  supersaturated. Otherwise it is a mix of two layers.

Both are for a humidity that does not become negative; the program sets it to zero there. At the second lowest boundary
above the ground, and above the level `NJKT2`, the program leaves the adjustment out and takes the humidity of the layer
above. At the lowest one temperature and humidity come from the lowest layer alone, and at the top of the model from the
highest. These choices are only in the comparison, `convection/Halves.lean`. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

/-- `PTENH` at first. `T` and `Φ` are the temperature and geopotential of the layer above, `T'` and `Φ'` those of the
layer below, and `Φh` is the geopotential at the boundary. -/
noncomputable def broughtTo (cp T Φ T' Φ' Φh : ℝ) : ℝ := (max (cp * T + Φ) (cp * T' + Φ') - Φh) / cp

theorem le_broughtTo {cp : ℝ} (hc : 0 < cp) (T Φ T' Φ' Φh : ℝ) :
    cp * T + Φ ≤ cp * broughtTo cp T Φ T' Φ' Φh + Φh ∧ cp * T' + Φ' ≤ cp * broughtTo cp T Φ T' Φ' Φh + Φh := by
  have : cp * broughtTo cp T Φ T' Φ' Φh + Φh = max (cp * T + Φ) (cp * T' + Φ') := by
    rw [broughtTo, mul_div_cancel₀ _ hc.ne', sub_add_cancel]
  rw [this]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

namespace Layer

variable (c : Layer) (f : ℝ → ℝ)

/-- `PTENH` and `PQENH`. `c.p` is the pressure at the boundary, `t` is `broughtTo`, and `q` and `s` are the humidity
of the layer above and the humidity at saturation in that layer. -/
noncomputable def halfLevel (t q s : ℝ) : ℝ × ℝ :=
  ((c.adjust f (t, s)).1, max (min q s + ((c.adjust f (t, s)).2 - s)) 0)

variable {c f} {t q s : ℝ}

theorem halfLevel_deficit (h : 0 ≤ min q s + ((c.adjust f (t, s)).2 - s)) :
    (c.adjust f (t, s)).2 - (c.halfLevel f t q s).2 = s - min q s := by
  rw [halfLevel, max_eq_left h]
  ring

theorem halfLevel_heat (h : 0 ≤ min q s + ((c.adjust f (t, s)).2 - s)) (h1 : f t = 1) (h2 : f (c.step f (t, s)).1 = 1) :
    (c.halfLevel f t q s).1 + c.Lv * (c.halfLevel f t q s).2 = t + c.Lv * min q s := by
  have e : (c.adjust f (t, s)).1 + c.Lv * (c.adjust f (t, s)).2 = t + c.Lv * s :=
    (step_heat h2).trans (step_heat (y := (t, s)) h1)
  rw [halfLevel, max_eq_left h]
  linarith

/-- The air at the boundary is never moister than the saturated air that the program brings there. -/
theorem halfLevel_le (h : 0 ≤ (c.adjust f (t, s)).2) : (c.halfLevel f t q s).2 ≤ (c.adjust f (t, s)).2 :=
  max_le (by linarith [min_le_right q s]) h

end Layer

end Bjerknes.Physics

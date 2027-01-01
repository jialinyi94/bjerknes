module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Supercooled rain that freezes in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1), section 4.13. Rain freezes slowly, drop by drop, if it made up
more than 80 % of rain and snow where freezing began, or if the program found no such place above, as for rain that
formed below 0 °C. In a step the amount is `b * (exp (α * x) - 1)`, where `x` is the temperature below 0 °C and `α` =
0.66 per K (Bigg 1953, Wisner 1972, as the code says). `b` grows with the time step and with a power of the rain,
2.67. The only limit is the rain `Q` itself, that in the layer at the start of the scheme. In contrast to melting and
to rain that had melted in part (`MeltingFreezing`), nothing in the code refers to the heat that freezing gives to the
air. Can this warm the air above 0 °C?

* `freezing_stops_iff`: **it cannot, at any temperature, exactly if `b * (exp (α * Q / γ) - 1) ≤ Q`**. Here `γ` is the
  amount that warms the air by 1 K, about 3 g per kg. So it is enough to look at the temperature from which all the
  rain would warm the air to 0 °C.
* `frozen_mem`: no more rain freezes than there is.

With the constants of the program and air densities up to 1.3 kg per m³, the condition holds up to about 6.5 g of rain
per kg of air with a time step of 3600 s, and up to about 9.5 g with 900 s. We computed this, but did not prove it. As
a mean over a grid box, 7 g per kg is rain of more than 300 mm per hour at the fall speed of the program. So we do not
expect the air to be warmed too far.

The statements are about this process alone, with constant latent heats and heat capacity and in exact arithmetic.
Where the program found no place above where freezing began, snow and ice also collect rain, which then freezes (after
4.9 in the code). This is not treated here. That the rate describes nature is not claimed.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

variable {b α γ x Q : ℝ}

/-- `ZFRZ` in 4.13 for rain that had melted: what freezes of the rain `Q` at `x` degrees below 0 °C. `b` is
`PTSPHY * RCL_CONST5R / ZRHO * ZLAMBDA ** RCL_CONST6R`, and `α` is `-RCL_FZRAB`.
The program also keeps `α * x` below 50, which matters only more than 75 K below 0 °C, and leaves out amounts below
1e-14. -/
noncomputable def frozen (b α Q x : ℝ) : ℝ := min Q (max (b * (exp (α * x) - 1)) 0)

theorem frozen_mem (hQ : 0 ≤ Q) : 0 ≤ frozen b α Q x ∧ frozen b α Q x ≤ Q :=
  ⟨le_min hQ (le_max_right _ _), min_le_left _ _⟩

/-- The exponential lies below its chord from 0. -/
private theorem exp_sub_one_le {t y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : exp (t * y) - 1 ≤ t * (exp y - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ y) (sub_nonneg.2 ht') ht (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  linarith

/-- **Freezing rain never warms the air above 0 °C**, whatever the temperature `x` below 0 °C, exactly if it does not at
the temperature from which all the rain would warm it to 0 °C. -/
theorem freezing_stops_iff (hb : 0 ≤ b) (hγ : 0 < γ) (hQ : 0 < Q) :
    (∀ x, 0 ≤ x → frozen b α Q x / γ ≤ x) ↔ b * (exp (α * (Q / γ)) - 1) ≤ Q := by
  simp only [div_le_iff₀ hγ]
  have X : 0 < Q / γ := div_pos hQ hγ
  constructor
  · intro H
    have c : Continuous fun x => b * (exp (α * x) - 1) := by fun_prop
    refine le_of_tendsto (c.continuousWithinAt (s := Set.Iio (Q / γ))) ?_
    filter_upwards [Ioo_mem_nhdsLT X] with x hx
    have l := (H x hx.1.le).trans_lt ((lt_div_iff₀ hγ).1 hx.2)
    exact (le_max_left _ _).trans ((min_lt_iff.1 l).resolve_left (lt_irrefl _)).le
  · intro h x hx
    rcases le_total (Q / γ) x with l | l
    · exact (min_le_left _ _).trans ((div_le_iff₀ hγ).1 l)
    · refine (min_le_right _ _).trans (max_le ?_ (by positivity))
      have t : x / (Q / γ) ≤ 1 := (div_le_one X).2 l
      have e := exp_sub_one_le (y := α * (Q / γ)) (div_nonneg hx X.le) t
      have i : x / (Q / γ) * (α * (Q / γ)) = α * x := by field_simp
      rw [i] at e
      calc b * (exp (α * x) - 1) ≤ b * (x / (Q / γ) * (exp (α * (Q / γ)) - 1)) := by gcongr
        _ = x / (Q / γ) * (b * (exp (α * (Q / γ)) - 1)) := by ring
        _ ≤ x / (Q / γ) * Q := by gcongr
        _ = x * γ := by field_simp

end Bjerknes.Physics

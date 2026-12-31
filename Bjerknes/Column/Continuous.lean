module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One column of air: continuous equations

Height `z` increases upwards, in m. `p` is pressure (Pa), `ρ` density (kg/m³), `T` temperature (K)
as a function of **pressure**. `g` is the acceleration of gravity and `R` the gas constant of the
air. Geopotential is `g * z`.
-/

@[expose] public section

namespace Bjerknes.Column

open Set

/-- A dry column in hydrostatic balance between heights `z₁` and `z₂`.

Temperature is given as a function of pressure. For `0 < g` and `0 < R` this loses nothing:
pressure is then strictly decreasing in height, so each pressure occurs at one height. -/
structure IsHydrostatic (g R z₁ z₂ : ℝ) (p ρ T : ℝ → ℝ) : Prop where
  /-- Hydrostatic balance, `dp/dz = -ρ g`. -/
  balance : ∀ z ∈ Icc z₁ z₂, HasDerivWithinAt p (-(ρ z * g)) (Icc z₁ z₂) z
  /-- The ideal gas law, `p = ρ R T`. -/
  gas : ∀ z ∈ Icc z₁ z₂, p z = ρ z * R * T (p z)
  pressure_pos : ∀ z ∈ Icc z₁ z₂, 0 < p z
  temperature_pos : ∀ z ∈ Icc z₁ z₂, 0 < T (p z)
  temperature_continuous : ContinuousOn T (p '' Icc z₁ z₂)

variable {g R z₁ z₂ : ℝ} {p ρ T : ℝ → ℝ}

/-- Part of a hydrostatic column is a hydrostatic column, so C1 and C2 hold between any two
heights in it. -/
theorem IsHydrostatic.mono (h : IsHydrostatic g R z₁ z₂ p ρ T) {a b : ℝ}
    (hab : Icc a b ⊆ Icc z₁ z₂) : IsHydrostatic g R a b p ρ T where
  balance z hz := (h.balance z (hab hz)).mono hab
  gas z hz := h.gas z (hab hz)
  pressure_pos z hz := h.pressure_pos z (hab hz)
  temperature_pos z hz := h.temperature_pos z (hab hz)
  temperature_continuous := h.temperature_continuous.mono (image_mono hab)

/-- **C1, hypsometric equation.** The geopotential difference between two heights is the integral
of `R T / p` over pressure. -/
theorem IsHydrostatic.hypsometric (h : IsHydrostatic g R z₁ z₂ p ρ T) (hR : 0 < R)
    (hz : z₁ ≤ z₂) : g * (z₂ - z₁) = ∫ q in p z₂..p z₁, R * T q / q := by
  have hcont : ContinuousOn p (Icc z₁ z₂) := fun z hz => (h.balance z hz).continuousWithinAt
  have hTcont : ContinuousOn (fun z => T (p z)) (Icc z₁ z₂) :=
    h.temperature_continuous.comp hcont (mapsTo_image _ _)
  have hρ : ∀ z ∈ Icc z₁ z₂, ρ z = p z / (R * T (p z)) := fun z hz => by
    have := h.temperature_pos z hz
    rw [eq_div_iff (by positivity)]
    linarith [h.gas z hz]
  have hρcont : ContinuousOn (fun z => -(ρ z * g)) (Icc z₁ z₂) := by
    refine ((ContinuousOn.congr ?_ hρ).mul continuousOn_const).neg
    exact hcont.div (continuousOn_const.mul hTcont) fun z hz =>
      (mul_pos hR (h.temperature_pos z hz)).ne'
  have key := intervalIntegral.integral_comp_mul_deriv'' (a := z₁) (b := z₂) (f := p)
    (f' := fun z => -(ρ z * g)) (g := fun q => R * T q / q)
    (by rwa [uIcc_of_le hz])
    (fun z hz' => by
      rw [min_eq_left hz, max_eq_right hz] at hz'
      exact ((h.balance z (Ioo_subset_Icc_self hz')).hasDerivAt
        (Icc_mem_nhds hz'.1 hz'.2)).hasDerivWithinAt)
    (by rwa [uIcc_of_le hz])
    (by
      rw [uIcc_of_le hz]
      refine (continuousOn_const.mul h.temperature_continuous).div continuousOn_id ?_
      rintro _ ⟨z, hz', rfl⟩
      exact (h.pressure_pos z hz').ne')
  rw [intervalIntegral.integral_symm, ← key]
  have : ∀ z ∈ uIcc z₁ z₂, ((fun q => R * T q / q) ∘ p) z * -(ρ z * g) = -g := by
    intro z hz'
    rw [uIcc_of_le hz] at hz'
    have hp := (h.pressure_pos z hz').ne'
    have hg := h.gas z hz'
    simp only [Function.comp]
    have hT : R * T (p z) / p z * ρ z = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hp]
      linarith
    linear_combination -g * hT
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The thickness of an isothermal layer. -/
theorem IsHydrostatic.isothermal_thickness {T₀ : ℝ}
    (h : IsHydrostatic g R z₁ z₂ p ρ fun _ => T₀) (hR : 0 < R) (hz : z₁ ≤ z₂) :
    g * (z₂ - z₁) = R * T₀ * Real.log (p z₁ / p z₂) := by
  have h₁ := h.pressure_pos z₁ (left_mem_Icc.2 hz)
  have h₂ := h.pressure_pos z₂ (right_mem_Icc.2 hz)
  rw [h.hypsometric hR hz, ← integral_one_div_of_pos h₂ h₁, ← intervalIntegral.integral_const_mul]
  simp only [mul_one_div]

/-- **C2, isothermal column.** Pressure decreases exponentially with height. For heights inside
the column, combine this with `IsHydrostatic.mono`. -/
theorem IsHydrostatic.isothermal_pressure {T₀ : ℝ}
    (h : IsHydrostatic g R z₁ z₂ p ρ fun _ => T₀) (hR : 0 < R) (hz : z₁ ≤ z₂) :
    p z₂ = p z₁ * Real.exp (-(g * (z₂ - z₁)) / (R * T₀)) := by
  have h₁ := h.pressure_pos z₁ (left_mem_Icc.2 hz)
  have h₂ := h.pressure_pos z₂ (right_mem_Icc.2 hz)
  have hT : 0 < T₀ := h.temperature_pos z₁ (left_mem_Icc.2 hz)
  rw [h.isothermal_thickness hR hz, neg_div, mul_div_cancel_left₀ _ (by positivity),
    Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end Bjerknes.Column

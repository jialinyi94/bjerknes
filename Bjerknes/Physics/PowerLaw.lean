module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Growth and decay by a power of the amount

The solution of `y' = a * y ^ (1 - s)` in closed form. The cloud scheme uses this equation for cloud droplets that
merge or are collected by rain (`CloudConversion`, `s` = -1.47 and -0.15, `a` < 0) and for ice crystals that grow
(`VapourGrowth`, `s` = 2/3 and `a` > 0).
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

variable {s a y t t' : ℝ}

/-- The solution at time `t` of `y' = a * y ^ (1 - s)`, from `y`. -/
noncomputable def powerLaw (s a y t : ℝ) : ℝ := (y ^ s + s * a * t) ^ s⁻¹

theorem powerLaw_zero (hs : s ≠ 0) (hy : 0 ≤ y) : powerLaw s a y 0 = y := by
  rw [powerLaw, mul_zero, add_zero, rpow_rpow_inv hy hs]

/-- **`powerLaw` solves the equation**, as long as the base of the power is positive. -/
theorem powerLaw_hasDerivAt (hs : s ≠ 0) (b : 0 < y ^ s + s * a * t) :
    HasDerivAt (powerLaw s a y) (a * powerLaw s a y t ^ (1 - s)) t := by
  have h : HasDerivAt (fun t => y ^ s + s * a * t) (s * a) t := by
    simpa using ((hasDerivAt_id t).const_mul (s * a)).const_add (y ^ s)
  have e : s⁻¹ * (1 - s) = s⁻¹ - 1 := by field_simp
  refine (h.rpow_const (p := s⁻¹) (Or.inl b.ne')).congr_deriv ?_
  rw [powerLaw, ← rpow_mul b.le, e]
  field_simp

/-- Two steps in a row are one step of the same total length. -/
theorem powerLaw_add (hs : s ≠ 0) (b : 0 ≤ y ^ s + s * a * t) :
    powerLaw s a (powerLaw s a y t) t' = powerLaw s a y (t + t') := by
  rw [powerLaw, powerLaw, rpow_inv_rpow b hs, powerLaw]
  ring_nf

end Bjerknes.Physics

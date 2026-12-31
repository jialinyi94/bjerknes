module

import Bjerknes.Column.Isothermal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples: ordering and isothermal error in a two-layer column at 250 K

Pressure rises linearly from the top to 1000 hPa at the surface.
-/

open Bjerknes.Column

namespace BjerknesTest.Isothermal

/-- Half-level pressure with value `top` at the top. -/
noncomputable def p (top : ℝ) (k : ℕ) : ℝ := top + (100000 - top) / 2 * k

theorem increasing {top : ℝ} (h : top < 100000) : ∀ i < 2, p top i < p top (i + 1) := by
  intro i _
  simp only [p]
  push_cast
  linarith

theorem not_special (i : ℕ) : ¬ IsSpecialTop (1 / 10) (p 1) i := by
  rintro ⟨-, h⟩
  norm_num [p] at h

/-- D2 for the lower layer. -/
example (phis : ℝ) := layerGeopotential_between_of_not_special (n := 2) (i := 1) (R := 287)
  (phis := phis) (T := fun _ => 250) (alphaTop := 1) (by norm_num) (by norm_num) (by norm_num)
  (not_special 1) (by norm_num [p]) (increasing (by norm_num) 1 (by norm_num))

/-- D2 for the special top layer: `alphaTop = 1` lies between 0 and `delta`. -/
example (phis : ℝ) :=
  have h : 1 < delta (1 / 10) (p 0) 0 := by
    rw [delta, ite_eq_left ⟨rfl, by norm_num [p]⟩, Real.lt_log_iff_exp_lt (by norm_num [p])]
    exact Real.exp_one_lt_d9.trans (by norm_num [p])
  layerGeopotential_between (n := 2) (i := 0) (R := 287) (phis := phis) (T := fun _ => 250)
    (δ := delta (1 / 10) (p 0)) (α := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
    one_pos h

/-- D2 for the whole column. -/
example (phis : ℝ) := halfGeopotential_lt (n := 2) (j := 0) (k := 2) (R := 287) (phis := phis)
  (T := fun _ => 250) (δ := delta (1 / 10) (p 1)) (by norm_num) le_rfl (by norm_num)
  (fun _ _ => by norm_num) fun i hi => delta_pos (not_special i)
    (by rw [p]; positivity) (increasing (by norm_num) i hi)

/-- D3 for half levels, up to the top. -/
example (phis : ℝ) := halfGeopotential_isothermal (n := 2) (k := 0) (R := 287) (T := 250)
  (phis := phis) (by norm_num) (by norm_num [p]) (increasing (top := 1) (by norm_num))
  (not_special 0)

/-- D3 for the upper layer with mean pressure. -/
example (phis : ℝ) := layerGeopotential_isothermal_error (n := 2) (i := 0) (R := 287) (T := 250)
  (phis := phis) (alphaTop := 1) (by norm_num) (by norm_num) (by norm_num [p])
  (increasing (top := 1) (by norm_num)) (not_special 0)

/-- D3 for the upper layer with `LAPRXPK` false. -/
example (phis : ℝ) := layerGeopotential_isothermal_alphaPressure (n := 2) (i := 0) (R := 287)
  (T := 250) (phis := phis) (toppres := 1 / 10) (by norm_num) (by norm_num [p])
  (increasing (top := 1) (by norm_num)) (alpha (1 / 10) 1 (p 1))

/-- D3 for the special top layer: no error with `alphaTop = log 2`. -/
example (phis : ℝ) :
    layerGeopotential 2 287 phis (fun _ => 250) (delta (1 / 10) (p 0))
        (alpha (1 / 10) (Real.log 2) (p 0)) 0
      = isothermalGeopotential 287 250 phis (p 0 2) (meanPressure (p 0) 0) := by
  have := layerGeopotential_isothermal_error_top (n := 2) (R := 287) (T := 250) (phis := phis)
    (toppres := 1 / 10) (alphaTop := Real.log 2) (by norm_num) (by norm_num) (by norm_num [p])
    (increasing (top := 0) (by norm_num))
  rwa [sub_self, zero_mul, sub_eq_zero] at this

end BjerknesTest.Isothermal

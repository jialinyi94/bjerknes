module

public import Bjerknes.Column.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From the continuous column to the discrete one (D1)

If temperature is constant within a layer, `delta` gives the exact thickness of the layer, and
`alpha` gives the exact mass-weighted mean of geopotential over the layer. By the hypsometric
equation (`IsHydrostatic.hypsometric`), geopotential at pressure `q` inside a layer is its value
at the base plus the integral of `R T / s` from `q` to the base.
-/

@[expose] public section

namespace Bjerknes.Column

open intervalIntegral

variable {toppres alphaTop R : ℝ} {p : ℕ → ℝ} {i : ℕ}

/-- **D1, thickness.** `R T δ` is the hypsometric integral over the layer. -/
theorem integral_eq_delta (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i)
    (hp : p i < p (i + 1)) (T : ℝ) :
    ∫ q in p i..p (i + 1), R * T / q = R * T * delta toppres p i := by
  rw [delta_of_not_special hs, ← integral_one_div_of_pos h0 (h0.trans hp), ← integral_const_mul]
  simp only [mul_one_div]

/-- The mean over a layer, weighted by mass, of geopotential relative to the base of the layer. -/
noncomputable def layerMean (R T : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∫ q in p i..p (i + 1), ∫ s in q..p (i + 1), R * T / s) / diff p i

private theorem layerMean_mul_diff (h0 : 0 ≤ p i) (hp : p i < p (i + 1)) (T : ℝ) :
    layerMean R T p i * diff p i
      = R * T * (diff p i - p i * (Real.log (p (i + 1)) - Real.log (p i))) := by
  have hb : 0 < p (i + 1) := h0.trans_lt hp
  have inner : ∫ q in p i..p (i + 1), ∫ s in q..p (i + 1), R * T / s
      = ∫ q in p i..p (i + 1), R * T * (Real.log (p (i + 1)) - Real.log q) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q hq => ?_)
    rw [Set.uIoc_of_le hp.le] at hq
    have hq0 : 0 < q := h0.trans_lt hq.1
    rw [← Real.log_div hb.ne' hq0.ne', ← integral_one_div_of_pos hq0 hb, ← integral_const_mul]
    simp only [mul_one_div]
  have hd : diff p i ≠ 0 := (sub_pos.2 hp).ne'
  rw [layerMean, div_mul_cancel₀ _ hd, inner, integral_const_mul,
    integral_sub (by simp) intervalIntegrable_log', integral_log, integral_const, smul_eq_mul, diff]
  ring

/-- **D1, layer mean.** `R T α` is the mass-weighted layer mean of geopotential relative to the
base of the layer. -/
theorem layerMean_eq_alpha (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i)
    (hp : p i < p (i + 1)) (T : ℝ) :
    layerMean R T p i = alpha toppres alphaTop p i * (R * T) := by
  have hd : diff p i ≠ 0 := (sub_pos.2 hp).ne'
  rw [← mul_left_inj' hd, layerMean_mul_diff h0.le hp, mul_right_comm (alpha _ _ _ _),
    alpha_mul_diff hs hd, delta_of_not_special hs, Real.log_div (h0.trans hp).ne' h0.ne']
  ring

/-- **D1, top layer.** If the pressure at the top of a layer is zero, the mass-weighted mean is
exactly `R T`. So `alphaTop = 1` is the mass-weighted mean, and `alphaTop = log 2` is not. -/
theorem layerMean_of_zero_top (h0 : p i = 0) (hp : p i < p (i + 1)) (T : ℝ) :
    layerMean R T p i = R * T := by
  have hd : diff p i ≠ 0 := (sub_pos.2 hp).ne'
  rw [← mul_left_inj' hd, layerMean_mul_diff h0.ge hp, h0, zero_mul, sub_zero]

end Bjerknes.Column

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

/-- **D1, layer mean.** `R T α` is the mean over the layer, weighted by mass, of geopotential
relative to the base of the layer. The pressure at the top of the layer may be zero. -/
theorem mean_eq_alpha (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 ≤ p i)
    (hp : p i < p (i + 1)) (T : ℝ) :
    (∫ q in p i..p (i + 1), ∫ s in q..p (i + 1), R * T / s) / diff p i
      = alpha toppres alphaTop p i * (R * T) := by
  have hb : 0 < p (i + 1) := h0.trans_lt hp
  have hd : 0 < diff p i := sub_pos.2 hp
  have inner : ∫ q in p i..p (i + 1), ∫ s in q..p (i + 1), R * T / s
      = ∫ q in p i..p (i + 1), R * T * (Real.log (p (i + 1)) - Real.log q) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q hq => ?_)
    rw [Set.uIoc_of_le hp.le] at hq
    have hq0 : 0 < q := h0.trans_lt hq.1
    rw [← Real.log_div hb.ne' hq0.ne', ← integral_one_div_of_pos hq0 hb, ← integral_const_mul]
    simp only [mul_one_div]
  have hα := alpha_mul_diff (alphaTop := alphaTop) hs hd.ne'
  rw [inner, integral_const_mul, integral_sub (by simp) intervalIntegrable_log', integral_log,
    integral_const, smul_eq_mul, div_eq_iff hd.ne', mul_right_comm (alpha _ _ _ _), hα,
    delta_of_not_special hs]
  rcases h0.eq_or_lt with h | h
  · rw [diff, ← h]
    ring
  · rw [Real.log_div hb.ne' h.ne', diff]
    ring

end Bjerknes.Column

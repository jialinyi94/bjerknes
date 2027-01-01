module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cover and evaporation of precipitation in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) keeps rain and snow as amounts per layer, but computes the part of
the layer that they cover from the cloud cover, from the top down (4.2). Outside the cloud, rain evaporates (4.4) and
snow sublimates (4.15, with the default `ISUBLSNOW = 1`).

Cover:
* `overlap_mem`, `le_overlap`: the cover is between 0 and 1, and does not shrink downwards by this formula.
* `overlap_max`, `overlap_random`: the cover is that of maximum-random overlap: below a cloud that precipitates over its
  whole area it is the larger of the two cloud covers; below a clear layer, the new cloud is independent of the rain.
* `cloud_le_overlap`, `cloud_le_shrunk`: where precipitation covers the cloud of the layer above, it also covers that of
  this layer, and this remains so when sublimation reduces the cover. **The condition is needed**: from a cover of 0 in
  the layer above, inside a cloud that does not grow downwards, the formula gives 0 again, whatever the cloud cover is
  (`overlap_start`). The program then takes the minimum of 0.1.

The program also sets the cover to 0 where nothing falls into or is in the layer (4.2), and where no rain or snow leaves
it (5.3). This is not defined here. The first counts falling ice, the second does not. So below a layer with ice cloud
that no snow leaves, the cover starts from 0 inside the cloud.

Evaporation, per step and averaged over the layer. Its rate is an empirical formula, and nothing here depends on it
except that it is not negative:
* `evaporation_le`: the amount has a bound that does not depend on the rate.
* `rain_subsaturated`: **rain alone never brings the layer above the relative humidity at which the scheme stops its
  evaporation**, also after the cooling, to first order in the change of temperature.
* `snow_subsaturated`: **snow alone never brings it above saturation over ice**, in the same sense. Above 0 °C the
  program takes saturation over liquid water here, but the larger decrease with cooling that belongs to ice.

Both use the humidity from before the step, so together they can go beyond: see `BjerknesTest`. At the end the scheme
checks for supersaturation (`SupersaturationCheck`). The stochastic perturbations of the amounts, off by default, are
not included. The statements are about exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `ZCOVPTOT` in 4.2 before the minimum `RCOVPMIN`: `c` is the cover in the layer above, `a'` and `a` are the cloud
covers above and here. `δ` is 1e-6. -/
def overlap (δ c a' a : K) : K := 1 - (1 - c) * (1 - max a a') / (1 - min a' (1 - δ))

/-- The cover after sublimation of the part `f` of the snow, before the minimum (4.15). -/
def shrunk (c a f : K) : K := c - max 0 ((c - a) * f)

/-- `ZDPEVAP`: what evaporates in the part `c` of the layer, where the humidity is `q` and evaporation stops at `s`.
`b` is the rate times the step, and `k` is `ZCORQSLIQ` or `ZCORQSICE`, 1 plus the decrease of the humidity at saturation
per evaporated amount that comes from the cooling. -/
def evaporation (c b k s q : K) : K := c * b * (s - q) / (1 + b * k)

/-- `ZQE` in 3.4: the humidity outside the cloud, if there is saturation `s` inside. `q` is the mean humidity, `a` the
cloud cover, and `ε` is 1e-14. -/
def environment (ε a s q : K) : K := (q - a * s) / max ε (1 - a)

/-- `ZQE` for snow: the same, kept between 0 and `s`. -/
def outside (ε a s q : K) : K := max 0 (min (environment ε a s q) s)

section Cover

variable {δ c a a' : K}

private theorem denominator_pos (hδ : 0 < δ) : 0 < 1 - min a' (1 - δ) := by linarith [min_le_right a' (1 - δ)]

private theorem factor_mem (hδ : 0 < δ) (ha : a ≤ 1) (ha' : a' ≤ 1) :
    0 ≤ (1 - max a a') / (1 - min a' (1 - δ)) ∧ (1 - max a a') / (1 - min a' (1 - δ)) ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.2 (max_le ha ha')) (denominator_pos hδ).le,
    (div_le_one (denominator_pos hδ)).2 (by linarith [le_max_right a a', min_le_left a' (1 - δ)])⟩

/-- The formula does not reduce the cover. -/
theorem le_overlap (hδ : 0 < δ) (hc : c ≤ 1) (ha : a ≤ 1) (ha' : a' ≤ 1) : c ≤ overlap δ c a' a := by
  have := mul_le_mul_of_nonneg_left (factor_mem hδ ha ha').2 (sub_nonneg.2 hc)
  rw [overlap, mul_div_assoc]
  linarith

theorem overlap_mem (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 1) (ha : a ≤ 1) (ha' : a' ≤ 1) :
    0 ≤ overlap δ c a' a ∧ overlap δ c a' a ≤ 1 := by
  refine ⟨hc.trans (le_overlap hδ hc' ha ha'), ?_⟩
  have := mul_nonneg (sub_nonneg.2 hc') (factor_mem hδ ha ha').1
  rw [overlap, mul_div_assoc]
  linarith

/-- **Maximum overlap** below a cloud that precipitates over its whole area. -/
theorem overlap_max (hδ : 0 < δ) (h : a' ≤ 1 - δ) : overlap δ a' a' a = max a a' := by
  have : 1 - a' ≠ 0 := by linarith
  rw [overlap, min_eq_left h]
  field_simp
  ring

/-- **Random overlap** below a clear layer. -/
theorem overlap_random (hδ : δ ≤ 1) (ha : 0 ≤ a) : 1 - overlap δ c 0 a = (1 - c) * (1 - a) := by
  rw [overlap, min_eq_left (by linarith), max_eq_left ha]
  ring

/-- **Precipitation covers the cloud if it does so in the layer above.** -/
theorem cloud_le_overlap (hδ : 0 < δ) (ha : a ≤ 1) (ha' : a' ≤ 1) (h : a' ≤ c) : max a a' ≤ overlap δ c a' a := by
  have d := denominator_pos (a' := a') hδ
  have : (1 - c) / (1 - min a' (1 - δ)) ≤ 1 := (div_le_one d).2 (by linarith [min_le_left a' (1 - δ)])
  have := mul_le_mul_of_nonneg_right this (sub_nonneg.2 (max_le ha ha'))
  rw [overlap, mul_div_right_comm]
  linarith

/-- Sublimation does not reduce the cover below that of the cloud. -/
theorem cloud_le_shrunk {f : K} (h : a ≤ c) (hf : 0 ≤ f) (hf' : f ≤ 1) : a ≤ shrunk c a f ∧ shrunk c a f ≤ c := by
  have := mul_le_mul_of_nonneg_left hf' (sub_nonneg.2 h)
  rw [shrunk, max_eq_right (mul_nonneg (sub_nonneg.2 h) hf)]
  exact ⟨by linarith, by linarith [mul_nonneg (sub_nonneg.2 h) hf]⟩

/-- Where precipitation begins inside a cloud that does not grow downwards, **the formula gives a cover of 0**,
whatever the cloud cover is. -/
theorem overlap_start (hδ : 0 < δ) (h' : a' ≤ 1 - δ) (h : a ≤ a') : overlap δ 0 a' a = 0 := by
  have : 1 - a' ≠ 0 := by linarith
  rw [overlap, min_eq_left h', max_eq_right h, sub_zero, one_mul, div_self this, sub_self]

end Cover

section Evaporation

variable {c b k s q : K}

/-- **The bound for what evaporates, for any rate.** -/
theorem evaporation_le (hc : 0 ≤ c) (hb : 0 ≤ b) (hk : 0 < k) (h : q ≤ s) :
    0 ≤ evaporation c b k s q ∧ evaporation c b k s q ≤ c * (s - q) / k := by
  have d := sub_nonneg.2 h
  refine ⟨by unfold evaporation; positivity, ?_⟩
  rw [evaporation, div_le_div_iff₀ (by positivity) hk]
  nlinarith [mul_nonneg hc d]

/-- **Rain alone does not evaporate beyond the relative humidity `r`.** On the right is `r` times the humidity at
saturation, reduced by the cooling. `e` is what evaporates; the scheme limits it also by the rain that is there. -/
theorem rain_subsaturated {r e : K} (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : 0 ≤ b) (hk : 1 ≤ k) (hr : r ≤ 1)
    (h : q ≤ r * s) (he : 0 ≤ e) (he' : e ≤ evaporation c b k (r * s) q) : q + e ≤ r * (s - (k - 1) * e) := by
  have k0 : 0 < k := by linarith
  have a := he'.trans (evaporation_le hc hb k0 h).2
  rw [le_div_iff₀ k0] at a
  nlinarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 h),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) he) (sub_nonneg.2 hr)]

/-- **Snow alone does not sublimate beyond saturation over ice.** The part `c` with snow lies outside the cloud. -/
theorem snow_subsaturated {ε a e : K} (hc : 0 ≤ c) (hc' : c ≤ 1 - a) (hε : ε ≤ 1 - a) (ha' : a < 1)
    (hb : 0 ≤ b) (hk : 1 ≤ k) (hs : 0 ≤ s) (h : q ≤ s) (he' : e ≤ evaporation c b k s (outside ε a s q)) :
    q + e ≤ s - (k - 1) * e := by
  have k0 : 0 < k := by linarith
  have u : 0 < 1 - a := by linarith
  have o : outside ε a s q ≤ s := max_le hs (min_le_right _ _)
  have m := he'.trans (evaporation_le hc hb k0 o).2
  rw [le_div_iff₀ k0] at m
  have l : (q - a * s) / (1 - a) ≤ outside ε a s q := by
    have : (q - a * s) / (1 - a) ≤ s := by
      rw [div_le_iff₀ u]
      linarith
    rw [outside, environment, max_eq_right hε, min_eq_left this]
    exact le_max_right _ _
  rw [div_le_iff₀ u] at l
  nlinarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 o)]

end Evaporation

end Bjerknes.Physics

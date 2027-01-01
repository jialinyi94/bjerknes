module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rain and snow that fall from convection

Section 2 of `CUFLXN` (`arpifs/phys_ec/cuflxn.F90`, CY48R1.1) computes how much rain and snow falls through each level
in the mass flux scheme. It goes through the column twice. In the cloud, precipitation forms in the updraught,
evaporates into the downdraught, melts, and a part goes to the cloud scheme (`inCloud`). From the cloud base down it
evaporates into the downdraught and into the air around it (`belowCloud`); this replaces what the first loop has
computed there.

* `convectivePrecipitation_nonneg`: **neither rain nor snow is negative at any level.**
* `inCloud_add`, `belowCloud_add`: **the water adds up in each layer.** If more would evaporate than falls, the
  program reduces the evaporation. Below the cloud it drops precipitation up to 1e-12 kg per m² and s. `CUMASTRN`
  takes what the vapour loses from the differences of the result in all layers but the lowest, so there this is not
  lost.
* `handed_le`: **the updraught hands over precipitation only where it grows**, and not more than it grows. So the
  evaporation is never reduced in a layer that hands something over, and there is nothing to correct where
  precipitation grows (`inCloud_of_nonneg`).
* `convectivePrecipitation_le`: **what reaches the ground and what the cloud scheme receives are together at most what
  forms.**
* `snowMelt_stops`: melting alone does not cool the air below 0 °C if `h * (1 + x / 2) ≤ 1`. Here `h` is the time step
  divided by 11880 s, and `x` is the wet-bulb temperature in °C. With a step of 900 s this holds up to 24 °C, with
  1800 s up to 11 °C, and with 3600 s up to 4.6 °C only. Above, the formula can melt more, if enough snow falls.
* `rainLoss_subsaturated`: below the cloud, evaporation into the air around alone never brings a layer above the
  relative humidity `r` at which it stops (0.7 to 0.92), if `3 * c * (1 + r * k) ≤ 1`, to first order in the change of
  temperature. Here `c` is the part of the area where it rains, and `k` says how much the humidity at saturation falls
  with the cooling. For deep convection `c` is 0.03, and we find that it holds up to 32 °C. For the other types `c`
  grows with the mean relative humidity at the base and the top of the cloud; at 27 °C and 950 hPa, with `r = 0.92`,
  it holds only up to a mean of about 82 %. Beyond, the limit allows more (`BjerknesTest`); whether the empirical rate
  ever gets there was not examined.

The last two are about one process and an explicit step. The temperature and humidity at the end of the step come from
the implicit solution (`ConvectionColumn`). The rate of evaporation (`evaporationRate`) and the wet-bulb temperature
(`wetBulb`) are empirical formulas. They are written here as they stand in the program, and no theorem says that they
are right. `wetBulb_le`: the second does not exceed the temperature below 34 °C at 850 hPa. What forms in the
updraught and what the downdraught takes up are inputs. We read from the code that nothing forms and nothing is handed
over from the cloud base down. The second loop takes the melting that the first has computed, from the snow before
this evaporation, and where snow melts the program replaces the humidity at saturation by that of the cooled air; both
are inputs here too. The conversion of the draughts to fluxes and their scaling (sections 1 and 1.5) are in
`ConvectiveFluxes`. The heat of melting is not treated. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The end of both loops: if rain and snow together are negative, both become zero; if one of them is negative, the
other makes up for it. The first component is rain, the second snow. -/
def settle (p : K × K) : K × K :=
  if p.1 + p.2 < 0 then (0, 0) else if p.1 < 0 then (0, p.2 + p.1) else if p.2 < 0 then (p.1 + p.2, 0) else p

/-- `ZTWETB`: an approximation of the wet-bulb temperature in K, from the temperature `T`, the pressure `p` in Pa, the
humidity `q` and the humidity at saturation `qs`. -/
def wetBulb (T p qs q : K) : K :=
  T - max 0 (qs - q) * (1329.31 + 0.0074615 * (p - 85000) - 40.637 * (T - 275))

theorem wetBulb_le {T p qs q : K} (h : 40.637 * (T - 275) ≤ 1329.31 + 0.0074615 * (p - 85000)) :
    wetBulb T p qs q ≤ T :=
  sub_le_self _ (mul_nonneg (le_max_left _ _) (sub_nonneg.2 h))

/-- `ZDRFL1`: the rate at which precipitation `t` evaporates below the cloud, before the limits of `rainLoss`. It falls
in the part `c` of the area. `p` and `pg` are the pressures at the upper boundary of the layer and at the ground, `dp`
is the difference of pressure across the layer, and `g` is gravity. -/
noncomputable def evaporationRate (g c qs q p pg t dp : ℝ) : ℝ :=
  0.000544 / g * max 0 (qs - q) * c * (√(p / pg) / 0.00509 * (t / c)) ^ (0.5777 : ℝ) * dp

theorem evaporationRate_nonneg {g c qs q p pg t dp : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (ht : 0 ≤ t) (hd : 0 ≤ dp) :
    0 ≤ evaporationRate g c qs q p pg t dp := by
  unfold evaporationRate
  positivity

/-- `ZRCUCOV`: the part of the area where it rains below the cloud. `c` is 0.05, `f` is 0.6, and `h` is the mean of the
relative humidities at the base and at the top of the cloud. -/
def rainArea (deep : Bool) (c f h : K) : K := if deep then c * f else c * (1 + (max 0.8 h - 0.8) / 0.025)

/-- Up to saturation, the area is at most 9 times `c`, which is 0.45. -/
theorem rainArea_le {deep : Bool} {c f h : K} (hc : 0 ≤ c) (hf : f ≤ 1) (hh : h ≤ 1) : rainArea deep c f h ≤ 9 * c := by
  have h1 : max 0.8 h ≤ 1 := max_le (by norm_num) hh
  cases deep
  · have : (max 0.8 h - 0.8) / 0.025 ≤ 8 := by rw [div_le_iff₀ (by norm_num)]; linarith
    simp only [rainArea, Bool.false_eq_true, ite_false]
    nlinarith
  · simp only [rainArea, ite_true]
    nlinarith

/-- `ZRHEBC`: the relative humidity at which evaporation below the cloud stops. -/
def humidityLimit (land deep : Bool) : K :=
  if land then (if deep then 0.7 else 0.75) else if deep then 0.85 else 0.92

/-- `PLGLAC` with the default `LMFGLAC`: what freezes in a layer. `g` is what freezes in the updraught, `w` is the
liquid part, and `v` is `PDMFDP`. In air at or below 0 °C there is no rain; the program counts the liquid part of what
evaporates into the downdraught here instead. -/
def freezing (cold : Bool) (g w v : K) : K := if cold then g + w * v else g

/-- `ZSNMLT`: what melts of the falling snow `s` in a layer per time. `x` is the wet-bulb temperature in °C, and `f` is
`ZCONS1A * (PAPH(JK+1) - PAPH(JK))`. -/
def snowMelt (f s x : K) : K := if 0 < s ∧ 0 < x then min s (f * (1 + x / 2) * x) else 0

/-- `PSNDE`: rain and snow that the updraught hands to the cloud scheme. `d` is `PLRAIN(JK+1) * PMFUDE_RATE(JK)`, `u` is
`PDMFUP + PDMFDP`, what forms in the updraught less what evaporates into the downdraught, `α` is the liquid part, and
`m` is what melts. -/
def handed (α d u m : K) : K × K := (max (min (d * α) (α * u)) 0, max (min (d * (1 - α)) ((1 - α) * u - m)) 0)

/-- A layer of the first loop: rain and snow at its lower boundary, from those at the upper one. -/
def inCloud (α d u m : K) (p : K × K) : K × K :=
  settle (p.1 + α * u + m - (handed α d u m).1, p.2 + (1 - α) * u - m - (handed α d u m).2)

/-- `-ZDRFL`: what evaporates below the cloud of the precipitation `t`. `e` is what the empirical rate gives, and `b` is
the limit that comes from the humidity. -/
def rainLoss (e b t : K) : K := -min 0 (max (max (t - e) (t - b)) 0 - t)

/-- A layer of the second loop, from the cloud base down. `v` is `PDMFDP`, `m` is the melting from the first loop, and
`δ` is 1e-12. -/
def belowCloud (δ α e b v m : K) (p : K × K) : K × K :=
  if p.1 + p.2 ≤ δ then (0, 0) else
    settle (p.1 + α * v + m - rainLoss e b (p.1 + p.2) * p.1 / (p.1 + p.2),
      p.2 + (1 - α) * v - m - rainLoss e b (p.1 + p.2) * p.2 / (p.1 + p.2))

/-- Rain and snow at each level, from the one above the top of the cloud. The cloud base is at level `n`: the layers
above it are those of the first loop, and the others those of the second. -/
def convectivePrecipitation (n : ℕ) (cloud below : ℕ → K × K → K × K) : ℕ → K × K
  | 0 => (0, 0)
  | k + 1 => (if k < n then cloud k else below k) (convectivePrecipitation n cloud below k)

variable {p : K × K} {α d u m f s x y h γ w e b t v δ q r c C k : K}

/-- Neither rain nor snow is negative afterwards. -/
theorem settle_nonneg (p : K × K) : 0 ≤ (settle p).1 ∧ 0 ≤ (settle p).2 := by
  unfold settle
  split_ifs <;> constructor <;> first | exact le_rfl | (dsimp only; linarith) | linarith

omit [IsStrictOrderedRing K] in
/-- Together they stay the same, unless they are negative. -/
theorem settle_add (p : K × K) : (settle p).1 + (settle p).2 = max (p.1 + p.2) 0 := by
  unfold settle
  split_ifs with h
  · rw [max_eq_right h.le]; simp
  all_goals rw [max_eq_left (not_lt.1 h)]
  all_goals dsimp only
  all_goals ring

theorem settle_of_nonneg (h : 0 ≤ p.1) (h' : 0 ≤ p.2) : settle p = p := by
  rw [settle, ite_eq_right (by linarith), ite_eq_right h.not_gt, ite_eq_right h'.not_gt]

/-- Not more melts than falls. -/
theorem snowMelt_mem (hf : 0 ≤ f) (hs : 0 ≤ s) : 0 ≤ snowMelt f s x ∧ snowMelt f s x ≤ s := by
  unfold snowMelt
  split_ifs with h
  · obtain ⟨-, hx⟩ := h
    exact ⟨le_min hs (by positivity), min_le_left _ _⟩
  · exact ⟨le_rfl, hs⟩

/-- **Melting alone does not cool the air below 0 °C** if `h * (1 + x / 2) ≤ 1`, where `h` is the time step divided by
`RTAUMEL`. `y` is the temperature of the air in °C, `w` turns a flux into an amount per kg of air, and `γ` is the amount
whose melting cools the air by 1 K. -/
theorem snowMelt_stops (hγ : 0 < γ) (hw : 0 ≤ w) (hf : w * f = h * γ) (hy : 0 ≤ y) (hxy : x ≤ y)
    (hc : h * (1 + x / 2) ≤ 1) : 0 ≤ y - w * snowMelt f s x / γ := by
  rw [sub_nonneg, div_le_iff₀ hγ]
  unfold snowMelt
  split_ifs with hx
  · calc w * min s (f * (1 + x / 2) * x) ≤ w * (f * (1 + x / 2) * x) := by gcongr; exact min_le_right _ _
      _ = h * (1 + x / 2) * (x * γ) := by linear_combination (1 + x / 2) * x * hf
      _ ≤ 1 * (x * γ) := by gcongr; exact mul_nonneg hx.2.le hγ.le
      _ ≤ y * γ := by rw [one_mul]; gcongr
  · rw [mul_zero]; positivity

/-- **Only where precipitation grows does the updraught hand over some of it**, and not more than it grows. -/
theorem handed_le (hα : 0 ≤ α) (hα' : α ≤ 1) (hm : 0 ≤ m) :
    0 ≤ (handed α d u m).1 ∧ 0 ≤ (handed α d u m).2 ∧ (handed α d u m).1 + (handed α d u m).2 ≤ max u 0 := by
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  have h1 : (handed α d u m).1 ≤ α * max u 0 :=
    max_le ((min_le_right _ _).trans (by gcongr; exact le_max_left _ _)) (by positivity)
  have h2 : (handed α d u m).2 ≤ (1 - α) * max u 0 := by
    have : 0 ≤ 1 - α := by linarith
    have : (1 - α) * u ≤ (1 - α) * max u 0 := by gcongr; exact le_max_left _ _
    exact max_le ((min_le_right _ _).trans (by linarith)) (by positivity)
  linarith

/-- **The water of a layer in the cloud adds up**: what leaves it below is what enters above, with what forms or
evaporates in it, less what is handed over. Not more evaporates than falls; the program reduces `PDMFDP` if needed. -/
theorem inCloud_add (hα : 0 ≤ α) (hα' : α ≤ 1) (hm : 0 ≤ m) (hp : 0 ≤ p.1 + p.2) :
    (inCloud α d u m p).1 + (inCloud α d u m p).2 =
      p.1 + p.2 + max u (-(p.1 + p.2)) - ((handed α d u m).1 + (handed α d u m).2) := by
  obtain ⟨h1, h2, h3⟩ := handed_le (d := d) (u := u) hα hα' hm
  rw [inCloud, settle_add]
  dsimp only
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu] at h3
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right hu] at h3
    rw [show (handed α d u m).1 = 0 by linarith, show (handed α d u m).2 = 0 by linarith,
      ← max_add_add_left, add_neg_cancel]
    ring_nf

/-- Where precipitation grows, the program has nothing to correct. -/
theorem inCloud_of_nonneg (hα : 0 ≤ α) (hα' : α ≤ 1) (hu : 0 ≤ u) (hm : 0 ≤ m) (hp : 0 ≤ p.1) (hmp : m ≤ p.2) :
    inCloud α d u m p =
      (p.1 + α * u + m - (handed α d u m).1, p.2 + (1 - α) * u - m - (handed α d u m).2) := by
  have h : 0 ≤ (1 - α) * u := mul_nonneg (by linarith) hu
  have h1 : (handed α d u m).1 ≤ α * u := max_le (min_le_right _ _) (by positivity)
  have h2 : (handed α d u m).2 ≤ max ((1 - α) * u - m) 0 := max_le_max_right _ (min_le_right _ _)
  refine settle_of_nonneg (by dsimp only; linarith) ?_
  dsimp only
  rcases le_total ((1 - α) * u - m) 0 with h' | h'
  · rw [max_eq_right h'] at h2; linarith
  · rw [max_eq_left h'] at h2; linarith

/-- What evaporates below the cloud is the smallest of what the rate gives, the limit, and what falls. -/
theorem rainLoss_eq (he : 0 ≤ e) (hb : 0 ≤ b) (ht : 0 ≤ t) : rainLoss e b t = min (min e b) t := by
  simp only [rainLoss, min_def, max_def]
  split_ifs <;> linarith

theorem rainLoss_nonneg (e b t : K) : 0 ≤ rainLoss e b t := neg_nonneg.2 (min_le_left _ _)

theorem rainLoss_le (hb : 0 ≤ b) : rainLoss e b t ≤ b :=
  neg_le.1 (le_min (by linarith) (by linarith [le_max_right (t - e) (t - b), le_max_left (max (t - e) (t - b)) 0]))

/-- **Rain alone never brings a layer below the cloud above the relative humidity `r` at which its evaporation stops**,
if `C * c * (1 + r * k) ≤ 1`. `C` is `RMFCFL`, by default 3, `c` is the part of the area where it rains, and `k` is the
decrease of the humidity at saturation `s` per evaporated amount that comes from the cooling. -/
theorem rainLoss_subsaturated (hw : 0 < w) (hc : 0 ≤ c) (hC : 0 ≤ C) (hrk : 0 ≤ r * k) (hcC : C * c * (1 + r * k) ≤ 1) :
    let x := w * rainLoss e (c * max 0 (r * s - q) * (C / w)) t
    q + x ≤ max q (r * (s - k * x)) := by
  intro x
  have h0 : 0 ≤ max 0 (r * s - q) := le_max_left _ _
  have hx : x ≤ C * c * max 0 (r * s - q) :=
    (mul_le_mul_of_nonneg_left (rainLoss_le (by positivity)) hw.le).trans_eq (by field_simp)
  rcases le_total (r * s - q) 0 with h | h
  · rw [max_eq_left h, mul_zero] at hx
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right h] at hx
    refine le_max_of_le_right ?_
    have : x * (1 + r * k) ≤ 1 * (r * s - q) := calc
      _ ≤ C * c * (r * s - q) * (1 + r * k) := by gcongr
      _ = C * c * (1 + r * k) * (r * s - q) := by ring
      _ ≤ _ := by gcongr
    linarith

omit [IsStrictOrderedRing K] in
/-- **The water of a layer below the cloud adds up**, as long as more falls into it than `δ`. -/
theorem belowCloud_add (hδ : 0 ≤ δ) (hp : δ < p.1 + p.2) :
    (belowCloud δ α e b v m p).1 + (belowCloud δ α e b v m p).2 =
      max (p.1 + p.2 + v - rainLoss e b (p.1 + p.2)) 0 := by
  have h : p.1 + p.2 ≠ 0 := (hδ.trans_lt hp).ne'
  rw [belowCloud, ite_eq_right hp.not_ge, settle_add]
  congr 1
  field_simp
  ring

/-- Precipitation does not grow below the cloud. -/
theorem belowCloud_le (hδ : 0 ≤ δ) (hv : v ≤ 0) (hp : 0 ≤ p.1 + p.2) :
    (belowCloud δ α e b v m p).1 + (belowCloud δ α e b v m p).2 ≤ p.1 + p.2 := by
  rcases le_or_gt (p.1 + p.2) δ with h | h
  · rw [belowCloud, ite_eq_left h]; simpa using hp
  · rw [belowCloud_add hδ h]
    exact max_le (by linarith [rainLoss_nonneg e b (p.1 + p.2)]) hp

theorem belowCloud_nonneg (δ α e b v m : K) (p : K × K) :
    0 ≤ (belowCloud δ α e b v m p).1 ∧ 0 ≤ (belowCloud δ α e b v m p).2 := by
  unfold belowCloud
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · exact settle_nonneg _

section Column

variable {n : ℕ} {A D U M A' E B V M' : ℕ → K}

/-- **Neither rain nor snow is negative at any level.** -/
theorem convectivePrecipitation_nonneg (n : ℕ) (δ : K) (A D U M A' E B V M' : ℕ → K) (k : ℕ) :
    let p := convectivePrecipitation n (fun k => inCloud (A k) (D k) (U k) (M k))
      (fun k => belowCloud δ (A' k) (E k) (B k) (V k) (M' k)) k
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  cases k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k =>
    dsimp only [convectivePrecipitation]
    split_ifs
    · exact settle_nonneg _
    · exact belowCloud_nonneg ..

/-- **What reaches the ground and what the updraught hands to the cloud scheme are together not more than what forms.**
`k` is any level at or below the cloud base `n`. -/
theorem convectivePrecipitation_le (hδ : 0 ≤ δ) (hA : ∀ k < n, 0 ≤ A k ∧ A k ≤ 1) (hM : ∀ k < n, 0 ≤ M k)
    (hV : ∀ k ≥ n, V k ≤ 0) {k : ℕ} (hk : n ≤ k) :
    let p := convectivePrecipitation n (fun k => inCloud (A k) (D k) (U k) (M k))
      (fun k => belowCloud δ (A' k) (E k) (B k) (V k) (M' k)) k
    p.1 + p.2 + ∑ j ∈ range n, ((handed (A j) (D j) (U j) (M j)).1 + (handed (A j) (D j) (U j) (M j)).2) ≤
      ∑ j ∈ range n, max (U j) 0 := by
  intro p
  have pos (k : ℕ) := convectivePrecipitation_nonneg n δ A D U M A' E B V M' k
  induction k, hk using Nat.le_induction with
  | base =>
    have key (i : ℕ) (hi : i ≤ n) :
        let p := convectivePrecipitation n (fun k => inCloud (A k) (D k) (U k) (M k))
          (fun k => belowCloud δ (A' k) (E k) (B k) (V k) (M' k)) i
        p.1 + p.2 + ∑ j ∈ range i, ((handed (A j) (D j) (U j) (M j)).1 + (handed (A j) (D j) (U j) (M j)).2) ≤
          ∑ j ∈ range i, max (U j) 0 := by
      induction i with
      | zero => simp [convectivePrecipitation]
      | succ i ih =>
        have h := ih (by omega)
        have hp := pos i
        dsimp only at h hp ⊢
        rw [convectivePrecipitation, ite_eq_left (by omega),
          inCloud_add (hA i hi).1 (hA i hi).2 (hM i hi) (add_nonneg hp.1 hp.2),
          sum_range_succ, sum_range_succ]
        linarith [max_le_max_left (U i) (neg_nonpos.2 (add_nonneg hp.1 hp.2))]
    exact key n le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hp := pos k
    dsimp only [p] at hp ⊢
    rw [convectivePrecipitation, ite_eq_right (by omega)]
    refine add_le_add_left ?_ _
    exact belowCloud_le hδ (hV k hk) (add_nonneg hp.1 hp.2)

end Column

end Bjerknes.Physics

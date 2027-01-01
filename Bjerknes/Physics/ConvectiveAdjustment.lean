module

public import Bjerknes.Physics.SaturationAdjustment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The adjustment to saturation in the draughts

`CUADJTQ` (`arpifs/phys_ec/cuadjtq.F90`, CY48R1.1) lets vapour condense, or water evaporate, until the air is about
saturated, and changes the temperature by the heat of this. It does two steps of Newton's method. `f` is the liquid
part of the mix of liquid and ice as a function of temperature. In the draughts it is `liquidPart 38`, with a mix down
to -38 °C (`LMFGLAC`), and in the updraught of shallow convection it is 1 (`LSCVLIQ`).

* `adjust`: both directions, for the air around the draughts (`KCALL = 3`).
* `condense`: only condensation, for the updraught (`KCALL = 1` and 6). `evaporate`: only evaporation, for the
  downdraught (`KCALL = 2`). Here only the first step decides; the second one may go back.
* `newton_eq`: for `liquidPart 23` a step is that of the cloud scheme, `Layer.newton`. Then `adjust` is also `KCALL =
  0`, 4 and 5.
* `step_heat`: **where all is liquid, a step keeps the temperature plus latent heat**, `T + Lv q`.
* `step_le`: **where all is liquid, the air is never supersaturated after a step**, whether it condensed or
  evaporated.
* `evaporate_mem`: so evaporation never goes too far. Both steps evaporate, and the air becomes moister and colder and
  stays at most saturated.
* `condense_mem`: after condensation the air is at most saturated too. The first step condenses too much or just
  enough, and the second one evaporates a part of it again.

All is liquid above 0 °C, and for shallow convection at any temperature. The last three statements are for
temperatures from `a`, at least 33 K, to 328 K (55 °C), where the cap on the vapour pressure does not act. They are
not proved for a mix with ice. The branch with smooth formulas (`LPHYLIN`) is not treated. Everything is in exact
arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

theorem exp_neg_ge {t : ℝ} (ht : 0 ≤ t) : 1 - t / 2 ≤ exp (-t) * (1 + t / 2) := by
  let g : ℝ → ℝ := fun t => exp (-t) * (1 + t / 2) + t / 2
  have hd (x : ℝ) : HasDerivAt g (-exp (-x) * (1 + x / 2) + exp (-x) * (1 / 2) + 1 / 2) x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    exact (h1.mul (h2.const_add 1)).add h2
  have m : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv]
    have : exp (-x) * (1 + x) ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos x), mul_one]
      linarith [add_one_le_exp x]
    linarith
  have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [g, neg_zero, exp_zero] at this
  linarith

/-- The tangent also lies below at lower temperatures. -/
theorem growth_tangent_left {c b T d : ℝ} (hb : b < T - d) (hd : 0 ≤ d) (h : 2 * (T - b) ≤ c * (273.16 - b)) :
    growth c b T * (1 - c * (273.16 - b) / (T - b) ^ 2 * d) ≤ growth c b (T - d) := by
  have u : 0 < T - b := by linarith
  have v : 0 < T - d - b := by linarith
  set k := c * (273.16 - b) with hk
  have hk0 : 0 < k := by linarith
  set t := k * d / ((T - b) * (T - d - b)) with ht
  have t0 : 0 ≤ t := by positivity
  have e : growth c b (T - d) = growth c b T * exp (-t) := by
    rw [growth, growth, ← exp_add]
    congr 1
    rw [ht, hk]
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have p : 0 < 1 + t / 2 := by positivity
  refine le_of_mul_le_mul_right (le_trans ?_ (exp_neg_ge t0)) p
  have : 1 - t / 2 - (1 - k / (T - b) ^ 2 * d) * (1 + t / 2)
      = k * d ^ 2 * (k - 2 * (T - b)) / (2 * (T - b) ^ 3 * (T - d - b)) := by
    rw [ht]
    field_simp
    ring
  have : 0 ≤ k * d ^ 2 * (k - 2 * (T - b)) / (2 * (T - b) ^ 3 * (T - d - b)) := by
    have : 0 ≤ k - 2 * (T - b) := by linarith
    positivity
  linarith
/-- `humidity_tangent` for either direction. -/
theorem humidity_tangent' {r x d : ℝ} (h : 0 < 1 - r * (x + d)) (h' : 0 < 1 - r * x) (hr : 0 ≤ r) :
    humidity r x + d * (1 / (1 - r * x)) ^ 2 ≤ humidity r (x + d) := by
  have : humidity r (x + d) - (humidity r x + d * (1 / (1 - r * x)) ^ 2)
      = r * d ^ 2 / ((1 - r * (x + d)) * (1 - r * x) ^ 2) := by
    rw [humidity, humidity]
    generalize hA : 1 - r * (x + d) = A at h
    generalize hB : 1 - r * x = B at h'
    field_simp
    rw [← hA, ← hB]
    ring
  have : 0 ≤ r * d ^ 2 / ((1 - r * (x + d)) * (1 - r * x) ^ 2) := by positivity
  linarith

namespace Layer

variable (c : Layer) (f : ℝ → ℝ)

/-- The humidity of saturated air. -/
noncomputable def saturated (T : ℝ) : ℝ :=
  saturationHumidity c.r c.p (c.e₀ * (f T * overLiquid T + (1 - f T) * overIce T))

/-- `FOELDCPMCU`: the latent heat of the mix of liquid and ice, over the heat capacity of dry air. -/
noncomputable def latent (T : ℝ) : ℝ := f T * c.Lv + (1 - f T) * c.Ls

/-- `FOEDEMCU`: for the relative change of the vapour pressure with temperature, times the latent heat. -/
noncomputable def slope (T : ℝ) : ℝ :=
  f T * (17.502 * (273.16 - 32.19) * c.Lv / (T - 32.19) ^ 2)
    + (1 - f T) * (22.587 * (273.16 - -0.7) * c.Ls / (T - -0.7) ^ 2)

/-- What the program divides by. -/
noncomputable def divisor (T : ℝ) : ℝ :=
  1 + c.saturated f T * (1 / (1 - c.r * min (1 / 2) (c.e₀ * (f T * overLiquid T + (1 - f T) * overIce T) / c.p)))
    * c.slope f T

/-- `ZCOND`: how much vapour condenses in a step of Newton's method for temperature and humidity `y`, before the limit.
Negative for evaporation. -/
noncomputable def surplus (y : ℝ × ℝ) : ℝ :=
  (y.2 - c.saturated f y.1) / c.divisor f y.1

/-- One step. -/
noncomputable def step (y : ℝ × ℝ) : ℝ × ℝ := (y.1 + c.latent f y.1 * c.surplus f y, y.2 - c.surplus f y)

/-- `KCALL = 3`. -/
noncomputable def adjust (y : ℝ × ℝ) : ℝ × ℝ := c.step f (c.step f y)

open Classical in
/-- `KCALL = 1`, and 6. -/
noncomputable def condense (y : ℝ × ℝ) : ℝ × ℝ := if 0 < c.surplus f y then c.adjust f y else y

open Classical in
/-- `KCALL = 2`. -/
noncomputable def evaporate (y : ℝ × ℝ) : ℝ × ℝ := if c.surplus f y < 0 then c.adjust f y else y

theorem saturated_eq (w T : ℝ) : c.saturated (liquidPart w) T = satur w c.r c.e₀ c.p T := rfl

theorem newton_eq (y : ℝ × ℝ) : c.newton y = c.step (liquidPart 23) y := rfl

variable {c f} {y : ℝ × ℝ} {a : ℝ}

theorem step_heat (hf : f y.1 = 1) : (c.step f y).1 + c.Lv * (c.step f y).2 = y.1 + c.Lv * y.2 := by
  simp only [step, latent, hf]
  ring

/-- Where all is liquid, without the cap on the vapour pressure. -/
theorem saturated_liquid {T : ℝ} (hf : f T = 1) (hp : c.e₀ * overLiquid T / c.p ≤ 1 / 2) :
    c.saturated f T = humidity c.r (c.e₀ * overLiquid T / c.p) := by
  rw [saturated, saturationHumidity, hf, one_mul, sub_self, zero_mul, add_zero, min_eq_right hp]

theorem one_le_divisor (hc : c.Valid) {T : ℝ} (h0 : 0 ≤ f T) (h1 : f T ≤ 1) : 1 ≤ c.divisor f T := by
  have := hc.Lv_nonneg
  have := hc.Ls_nonneg
  have := overLiquid_pos T
  have := overIce_pos T
  have : 0 < f T * overLiquid T + (1 - f T) * overIce T := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have : 0 ≤ (1 - f T) * overIce T := mul_nonneg (by linarith) (by linarith)
      positivity
  have : 0 ≤ c.saturated f T := (saturationHumidity_pos hc.r_lt hc.p_pos (mul_pos hc.e₀_pos this)).le
  have : 0 ≤ 1 - f T := by linarith
  have : 0 ≤ 1 - c.r * min (1 / 2) (c.e₀ * (f T * overLiquid T + (1 - f T) * overIce T) / c.p) := by
    nlinarith [min_le_left (1 / 2) (c.e₀ * (f T * overLiquid T + (1 - f T) * overIce T) / c.p), hc.r_lt, hc.r_nonneg]
  have : (0 : ℝ) ≤ 17.502 * (273.16 - 32.19) * c.Lv / (T - 32.19) ^ 2 := by
    have : (0 : ℝ) ≤ 17.502 * (273.16 - 32.19) := by norm_num
    positivity
  have : (0 : ℝ) ≤ 22.587 * (273.16 - -0.7) * c.Ls / (T - -0.7) ^ 2 := by
    have : (0 : ℝ) ≤ 22.587 * (273.16 - -0.7) := by norm_num
    positivity
  rw [divisor, slope]
  exact le_add_of_nonneg_right (by positivity)

/-- There is a surplus if the air is supersaturated. -/
theorem surplus_pos_iff (hc : c.Valid) (h0 : 0 ≤ f y.1) (h1 : f y.1 ≤ 1) :
    0 < c.surplus f y ↔ c.saturated f y.1 < y.2 := by
  rw [surplus, div_pos_iff_of_pos_right (by linarith [one_le_divisor hc h0 h1]), sub_pos]

theorem surplus_nonpos (hc : c.Valid) (h0 : 0 ≤ f y.1) (h1 : f y.1 ≤ 1) (h : y.2 ≤ c.saturated f y.1) :
    c.surplus f y ≤ 0 := not_lt.1 fun k => h.not_gt ((surplus_pos_iff hc h0 h1).1 k)

/-- **After a step the air is at most saturated.** -/
theorem step_le (hc : c.Valid) (hf : f y.1 = 1) (hf' : f (c.step f y).1 = 1) (hT : 32.19 < y.1) (hT' : y.1 ≤ 328)
    (h : 32.19 < (c.step f y).1) (h' : (c.step f y).1 ≤ 328) (hp : c.e₀ * overLiquid y.1 / c.p ≤ 1 / 2)
    (hp' : c.e₀ * overLiquid (c.step f y).1 / c.p ≤ 1 / 2) :
    (c.step f y).2 ≤ c.saturated f (c.step f y).1 := by
  obtain ⟨T, q⟩ := y
  have hr := hc.r_nonneg
  have he := hc.e₀_pos
  have hp0 := hc.p_pos
  have e : c.surplus f (T, q) * c.divisor f T = q - c.saturated f T := by
    rw [surplus, div_mul_cancel₀]
    have := one_le_divisor (T := T) hc (hf.symm ▸ zero_le_one) hf.le
    linarith
  rw [saturated_liquid hf' hp']
  have l : f T = 1 := hf
  rw [divisor, saturated_liquid l hp, slope, l] at e
  simp only [step, latent, l] at h h' hp' hp hT hT' ⊢
  generalize c.surplus f (T, q) = z at *
  simp only [one_mul, sub_self, zero_mul, add_zero, min_eq_right hp] at *
  set u : ℝ := 17.502 * (273.16 - 32.19) / (T - 32.19) ^ 2 with hu
  have t : overLiquid T * (1 + u * (c.Lv * z)) ≤ overLiquid (T + c.Lv * z) := by
    rcases le_total 0 (c.Lv * z) with d | d
    · exact growth_tangent (by linarith) d (by linarith)
    · have := growth_tangent_left (c := 17.502) (b := 32.19) (T := T) (d := -(c.Lv * z)) (by linarith)
        (by linarith) (by linarith)
      rw [sub_neg_eq_add, mul_neg, sub_neg_eq_add] at this
      exact this
  have g0 := overLiquid_pos T
  set x := c.e₀ * overLiquid T / c.p with hx
  have x0 : 0 < x := by positivity
  have x1 : x + x * (u * (c.Lv * z)) ≤ c.e₀ * overLiquid (T + c.Lv * z) / c.p := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t he.le) hp0.le
    refine le_trans (le_of_eq ?_) this
    rw [hx]
    ring
  have rx : 0 < 1 - c.r * x := by nlinarith [hc.r_lt]
  have q' : q - z = humidity c.r x + x * (u * (c.Lv * z)) * (1 / (1 - c.r * x)) ^ 2 := by
    rw [humidity] at e ⊢
    linear_combination -e
  rw [q']
  rcases le_total 0 (x + x * (u * (c.Lv * z))) with s | s
  · refine le_trans ?_ (humidity_mono hr hc.r_lt s x1 hp')
    exact humidity_tangent' (by nlinarith [hc.r_lt]) rx hr
  · have i : 1 ≤ 1 / (1 - c.r * x) := by rw [le_div_iff₀ rx]; nlinarith
    have : 0 ≤ humidity c.r (c.e₀ * overLiquid (T + c.Lv * z) / c.p) := by
      have := overLiquid_pos (T + c.Lv * z)
      have : 0 < c.e₀ * overLiquid (T + c.Lv * z) / c.p := by positivity
      have : 0 < 1 - c.r * (c.e₀ * overLiquid (T + c.Lv * z) / c.p) := by nlinarith [hc.r_lt]
      rw [humidity]
      positivity
    refine le_trans ?_ this
    rw [humidity]
    generalize 1 / (1 - c.r * x) = I at i ⊢
    nlinarith [mul_nonneg x0.le (mul_nonneg (by linarith : (0 : ℝ) ≤ I) (by linarith : (0 : ℝ) ≤ I - 1)),
      mul_le_mul_of_nonneg_right s (sq_nonneg I)]

theorem saturated_mono (hc : c.Valid) (ha : 32.19 < a) (hf : ∀ T, a ≤ T → f T = 1) {T T' : ℝ} (hT : a ≤ T)
    (h : T ≤ T') : c.saturated f T ≤ c.saturated f T' := by
  rw [saturated, saturated, hf T hT, hf T' (hT.trans h)]
  simp only [one_mul, sub_self, zero_mul, add_zero]
  exact saturationHumidity_mono hc.r_nonneg hc.r_lt hc.p_pos (mul_pos hc.e₀_pos (overLiquid_pos T)).le
    (mul_le_mul_of_nonneg_left (growth_mono (by norm_num) (by norm_num) (ha.trans_le hT) h) hc.e₀_pos.le)

theorem pressure_le (hc : c.Valid) (ha : 32.19 < a) {T T' : ℝ} (hT : a ≤ T) (h : T ≤ T')
    (hp : c.e₀ * overLiquid T' / c.p ≤ 1 / 2) : c.e₀ * overLiquid T / c.p ≤ 1 / 2 :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (growth_mono (by norm_num) (by norm_num) (ha.trans_le hT) h) hc.e₀_pos.le) hc.p_pos.le).trans hp

/-- **Evaporation makes the air moister and colder, and never supersaturated.** The temperature stays at least `a`. -/
theorem evaporate_mem (hc : c.Valid) (ha : 32.19 < a) (hf : ∀ T, a ≤ T → f T = 1) (hT : y.1 ≤ 328)
    (hp : c.e₀ * overLiquid y.1 / c.p ≤ 1 / 2) (h1 : a ≤ (c.step f y).1) (h2 : a ≤ (c.adjust f y).1)
    (h0 : a ≤ y.1) (hq : y.2 ≤ c.saturated f y.1) :
    (c.evaporate f y).1 ≤ y.1 ∧ y.2 ≤ (c.evaporate f y).2 ∧
      (c.evaporate f y).2 ≤ c.saturated f (c.evaporate f y).1 := by
  rw [evaporate]
  split_ifs with hz
  swap
  · exact ⟨le_rfl, le_rfl, hq⟩
  have L := hc.Lv_nonneg
  have t1 : (c.step f y).1 ≤ y.1 := by
    simp only [step, latent, hf _ h0]
    nlinarith
  have s1 := step_le hc (hf _ h0) (hf _ h1) (by linarith) hT (by linarith) (by linarith) hp
    (pressure_le hc ha h1 t1 hp)
  have z2 := surplus_nonpos hc (by rw [hf _ h1]; norm_num) (hf _ h1).le s1
  have t2 : (c.adjust f y).1 ≤ (c.step f y).1 := by
    rw [adjust, step.eq_def c f (c.step f y)]
    simp only [latent, hf _ h1]
    nlinarith
  refine ⟨t2.trans t1, ?_, ?_⟩
  · have a1 : (c.step f y).2 = y.2 - c.surplus f y := rfl
    have a2 : (c.adjust f y).2 = (c.step f y).2 - c.surplus f (c.step f y) := rfl
    linarith
  · exact step_le hc (hf _ h1) (hf _ h2) (by linarith) (by linarith) (ha.trans_le h2) (t2.trans (t1.trans hT))
      (pressure_le hc ha h1 t1 hp) (pressure_le hc ha h2 (t2.trans t1) hp)

/-- **Condensation makes the air drier and warmer, and leaves no supersaturation.** The second step evaporates a part of
what the first one condensed. -/
theorem condense_mem (hc : c.Valid) (ha : 32.19 < a) (hf : ∀ T, a ≤ T → f T = 1) (h0 : a ≤ y.1)
    (h1 : (c.step f y).1 ≤ 328) (h2 : a ≤ (c.adjust f y).1) (hp : c.e₀ * overLiquid (c.step f y).1 / c.p ≤ 1 / 2)
    (hq : c.saturated f y.1 < y.2) :
    y.1 ≤ (c.condense f y).1 ∧ (c.step f y).2 ≤ (c.condense f y).2 ∧ (c.condense f y).2 ≤ y.2 ∧
      (c.condense f y).2 ≤ c.saturated f (c.condense f y).1 := by
  have hz := (surplus_pos_iff (y := y) hc (by rw [hf _ h0]; norm_num) (hf _ h0).le).2 hq
  rw [condense, ite_eq_left hz]
  have L := hc.Lv_nonneg
  have t1 : y.1 ≤ (c.step f y).1 := by
    simp only [step, latent, hf _ h0]
    nlinarith
  have h1' := h0.trans t1
  have s1 := step_le hc (hf _ h0) (hf _ h1') (by linarith) (t1.trans h1) (by linarith) h1
    (pressure_le hc ha h0 t1 hp) hp
  have z2 := surplus_nonpos hc (by rw [hf _ h1']; norm_num) (hf _ h1').le s1
  have t2 : (c.adjust f y).1 ≤ (c.step f y).1 := by
    rw [adjust, step.eq_def c f (c.step f y)]
    simp only [latent, hf _ h1']
    nlinarith
  have s2 : (c.adjust f y).2 ≤ c.saturated f (c.adjust f y).1 :=
    step_le hc (hf _ h1') (hf _ h2) (by linarith) h1 (ha.trans_le h2) (t2.trans h1) hp (pressure_le hc ha h2 t2 hp)
  have a2 : (c.adjust f y).2 = (c.step f y).2 - c.surplus f (c.step f y) := rfl
  have e1 := step_heat (c := c) (hf _ h0)
  have e2 : (c.adjust f y).1 + c.Lv * (c.adjust f y).2 = _ := step_heat (c := c) (hf _ h1')
  have d : (c.adjust f y).2 ≤ y.2 := by
    by_contra k
    have k := not_le.1 k
    have : (c.adjust f y).1 ≤ y.1 := by nlinarith
    linarith [saturated_mono hc ha hf h2 this]
  exact ⟨by nlinarith, by linarith, d, s2⟩

end Layer

end Bjerknes.Physics

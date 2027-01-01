module

public import Bjerknes.Physics.Saturation
public import Mathlib.Tactic.LinearCombination

/-!
# Removing supersaturation

`CLOUD_SUPERSATCHECK` (`arpifs/phys_ec/cloud_supersatcheck.F90`, CY48R1.1) for one point. The cloud scheme, its
saturation adjustment and `SLTEND` call it at their end. Where there is more vapour than allowed, it turns some into
cloud, which warms the air, and increases the part of the area that is cloudy.

In cloud, humidity may reach the saturation value `satur`, over the mix of liquid and ice. In clear air it may be higher
below 0 °C, `inClear`. `bound` is the mean over both areas.

* `check_water`, `check_heat`: **vapour that is lost becomes liquid or ice, and the warming is what this releases.** The
  second holds as `CLOUDSC` and `SLTEND` call the routine. The saturation adjustment calls it with another rule for liquid
  and ice (`KFTLIQICE = 2`). Then the returned warming does not match, and the caller computes its own.
* `satur_le_inClear`: between 160 K and 328 K (55 °C) the bound in clear air is not below that in cloud.
* `condensed_nonneg`, `condensed_le`: so the check only turns vapour into cloud, never the reverse, and leaves at least
  the bound for the new cloudy area. Humidity does not become negative.
* `newCloud_mem`: the cloudy area does not shrink, and stays at most the whole area.
* `check_warm`: **above 0 °C no supersaturation is left**, although the program does only one step of Newton's method and
  the air becomes warmer. This holds up to 328 K, before and after.

The last statement is not proved below 0 °C, where the new cloud may cover only a part of the area and the correction
leaves out some terms of the derivative.

The program first raises the temperature to at least 160 K and puts the cloudy area between 0 and 1; `T` and `a` are the
values after that. (For `KFTLIQICE = 2` the program compares the temperature before that with -38 °C. This differs only
for air that is colder than 160 K and becomes warmer by 75 K.) `SLTEND` and `CLOUDSC` add the change to the values
before it. Where the area was above 1, it stays so. Everything is in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

/-- Constants and the state of the layer. -/
structure Layer where
  /-- `RETV`, the gas constant of vapour over that of dry air, minus 1. -/
  r : ℝ
  /-- `R2ES`. -/
  e₀ : ℝ
  /-- Pressure. -/
  p : ℝ
  /-- `RALVDCP`, the heat of evaporation over the heat capacity of dry air. -/
  Lv : ℝ
  /-- `RALSDCP`, the same for sublimation. -/
  Ls : ℝ
  /-- `RSSICEFACTOR`, the time step over the time scale of 3 hours, at most 1. -/
  s : ℝ

/-- What we assume of them. -/
structure Layer.Valid (c : Layer) : Prop where
  r_nonneg : 0 ≤ c.r
  r_lt : c.r < 1
  e₀_pos : 0 < c.e₀
  p_pos : 0 < c.p
  Lv_nonneg : 0 ≤ c.Lv
  Ls_nonneg : 0 ≤ c.Ls
  s_nonneg : 0 ≤ c.s
  s_le : c.s ≤ 1

/-- `FOEEW` without the factor `R2ES`: over liquid above 0 °C and over ice from there down. -/
noncomputable def overPure (T : ℝ) : ℝ := if 273.16 < T then overLiquid T else overIce T

namespace Layer

variable (c : Layer) (ε q a T : ℝ)

/-- `ZFOKOOP`: a multiple of the value over ice, but not more than that over liquid. -/
noncomputable def koop : ℝ :=
  min (min (1 / 2) (c.e₀ * overPure T / c.p) * (2.583 - 0.0048116 * T)) (min (1 / 2) (c.e₀ * overLiquid T / c.p))

/-- `ZQSMIX`: the largest humidity in cloud. -/
noncomputable def inCloud : ℝ := satur 23 c.r c.e₀ c.p T

/-- `ZQSLIQK`: the largest humidity in clear air. -/
noncomputable def inClear : ℝ := (humidity c.r (c.koop T) + c.inCloud T) / 2

/-- `ZQSLIM`: the largest mean humidity where the part `a` of the area is cloudy. -/
noncomputable def bound : ℝ := a * c.inCloud T + (1 - a) * c.inClear T

/-- `ZCORQSMIX`. -/
noncomputable def correction : ℝ :=
  1 + c.inCloud T * (1 / (1 - c.r * min (1 / 2) (c.e₀ * overMixed 23 T / c.p)))
    * (liquidPart 23 T * (17.502 * (273.16 - 32.19) * c.Lv / (T - 32.19) ^ 2)
      + (1 - liquidPart 23 T) * (22.587 * (273.16 - -0.7) * c.Ls / (T - -0.7) ^ 2))

open Classical in
/-- `PA_ADJ`: the change of the cloudy area. -/
noncomputable def newCloud : ℝ :=
  if ε < max (q - c.bound a T) 0 then (1 - a) * (liquidPart 23 T + (1 - liquidPart 23 T) * c.s) else 0

open Classical in
/-- `ZCOND`: how much vapour becomes cloud. -/
noncomputable def condensed : ℝ :=
  if ε < max (q - c.bound a T) 0 then (q - c.bound (a + c.newCloud ε q a T) T) / c.correction T
  else max (q - c.bound a T) 0

/-- `PT_ADJ`: the change of temperature. -/
noncomputable def addHeat : ℝ := (liquidPart 23 T * c.Lv + (1 - liquidPart 23 T) * c.Ls) * c.condensed ε q a T

/-- `PQ_ADJ`: the change of vapour. -/
noncomputable def addVapour : ℝ := -c.condensed ε q a T

open Classical in
/-- The liquid part of the new cloud. For `KFTLIQICE = 2`, here `warmAll`, all of it is liquid down to -38 °C. -/
noncomputable def newLiquidPart (warmAll : Bool) : ℝ :=
  if warmAll then if 235.16 ≤ T + c.addHeat ε q a T then 1 else 0 else liquidPart 23 T

/-- `PL_ADJ`: the change of liquid. -/
noncomputable def addLiquid (warmAll : Bool) : ℝ := c.condensed ε q a T * c.newLiquidPart ε q a T warmAll

/-- `PI_ADJ`: the change of ice. -/
noncomputable def addIce (warmAll : Bool) : ℝ := c.condensed ε q a T * (1 - c.newLiquidPart ε q a T warmAll)

/-- **No water is lost.** -/
theorem check_water (warmAll : Bool) :
    c.addVapour ε q a T + c.addLiquid ε q a T warmAll + c.addIce ε q a T warmAll = 0 := by
  rw [addVapour, addLiquid, addIce]
  ring

/-- **The warming is the heat that condensation and deposition release**, for `KFTLIQICE = 1`. -/
theorem check_heat :
    c.addHeat ε q a T = c.Lv * c.addLiquid ε q a T false + c.Ls * c.addIce ε q a T false := by
  simp only [addHeat, addLiquid, addIce, newLiquidPart, Bool.false_eq_true, ite_false]
  ring

end Layer

/-- Above -23 °C the pressure over liquid is at most 1.268 times that over ice. -/
theorem overLiquid_le {T : ℝ} (hT : 250.16 ≤ T) : overLiquid T ≤ 1.268 * overIce T := by
  have e : exp (0.23 : ℝ) ≤ 1.268 := by
    have a := add_one_le_exp (-(0.0575 : ℝ))
    have b : exp (0.0575 : ℝ) ≤ 1 / 0.9425 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [exp_pos (0.0575 : ℝ), exp_neg (0.0575 : ℝ), mul_inv_cancel₀ (exp_pos (0.0575 : ℝ)).ne']
    calc exp (0.23 : ℝ) = exp 0.0575 ^ 4 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (1 / 0.9425) ^ 4 := by gcongr
      _ ≤ 1.268 := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (overIce_pos T).le)
  rw [overIce, growth, ← exp_add]
  refine exp_le_exp.2 ?_
  have a : 0 < T - 32.19 := by linarith
  have b : 0 < T - -0.7 := by linarith
  rw [← sub_le_iff_le_add, div_sub_div _ _ a.ne' b.ne', div_le_iff₀ (mul_pos a b)]
  nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 hT)]

/-- The formula for the vapour pressure lies above its tangent, up to very high temperatures. -/
theorem growth_tangent {c b T d : ℝ} (hb : b < T) (hd : 0 ≤ d) (h : 2 * (T + d - b) ≤ c * (273.16 - b)) :
    growth c b T * (1 + c * (273.16 - b) / (T - b) ^ 2 * d) ≤ growth c b (T + d) := by
  have u : 0 < T - b := by linarith
  have v : 0 < T + d - b := by linarith
  set k := c * (273.16 - b) with hk
  have hk0 : 0 ≤ k := by linarith
  set y := k * d / ((T - b) * (T + d - b)) with hy
  have y0 : 0 ≤ y := by positivity
  have e : growth c b (T + d) = growth c b T * exp y := by
    rw [growth, growth, ← exp_add]
    congr 1
    rw [hy, hk]
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine le_trans ?_ (quadratic_le_exp_of_nonneg y0)
  have : y + y ^ 2 / 2 - k / (T - b) ^ 2 * d
      = k * d ^ 2 * (k - 2 * (T + d - b)) / (2 * (T - b) ^ 2 * (T + d - b) ^ 2) := by
    rw [hy]
    field_simp
    ring
  have : 0 ≤ k * d ^ 2 * (k - 2 * (T + d - b)) / (2 * (T - b) ^ 2 * (T + d - b) ^ 2) := by
    have : 0 ≤ k - 2 * (T + d - b) := by linarith
    positivity
  linarith

/-- So does humidity as a function of the ratio of pressures. -/
theorem humidity_tangent {r x d : ℝ} (hr : 0 ≤ r) (h : r * x < 1) (h' : r * (x + d) < 1) :
    humidity r x + d * (1 / (1 - r * x)) ^ 2 ≤ humidity r (x + d) := by
  have a : 0 < 1 - r * (x + d) := by linarith
  have b : 0 < 1 - r * x := by linarith
  have : humidity r (x + d) - (humidity r x + d * (1 / (1 - r * x)) ^ 2)
      = r * d ^ 2 / ((1 - r * (x + d)) * (1 - r * x) ^ 2) := by
    rw [humidity, humidity]
    generalize hA : 1 - r * (x + d) = A at a
    generalize hB : 1 - r * x = B at b
    field_simp
    rw [← hA, ← hB]
    ring
  have : 0 ≤ r * d ^ 2 / ((1 - r * (x + d)) * (1 - r * x) ^ 2) := by positivity
  linarith

namespace Layer

variable {c : Layer} {ε q a T : ℝ}

theorem inCloud_pos (hc : c.Valid) : 0 < c.inCloud T :=
  saturationHumidity_pos hc.r_lt hc.p_pos (mul_pos hc.e₀_pos (overMixed_pos 23 T))

/-- **The bound in clear air is not below that in cloud.** -/
theorem satur_le_inClear (hc : c.Valid) (hT : 160 ≤ T) (hT' : T ≤ 328) : c.inCloud T ≤ c.inClear T := by
  have he := hc.e₀_pos
  have hp := hc.p_pos
  have ⟨l0, l1⟩ := liquidPart_mem 23 T
  have i0 := overIce_pos T
  have f1 : 1 ≤ 2.583 - 0.0048116 * T := by linarith
  have x0 : 0 ≤ min (1 / 2) (c.e₀ * overPure T / c.p) := by
    refine le_min (by norm_num) (div_nonneg (mul_nonneg he.le ?_) hp.le)
    rw [overPure]
    split_ifs
    exacts [(overLiquid_pos T).le, i0.le]
  have liq : overMixed 23 T ≤ overLiquid T := by
    rcases le_total T 273.16 with h | h
    · rw [overMixed]
      nlinarith [overIce_le_overLiquid (by linarith) h]
    · exact (overMixed_warm (by norm_num) h).le
  have pure : overMixed 23 T ≤ overPure T * (2.583 - 0.0048116 * T) := by
    rw [overPure]
    split_ifs with h
    · exact liq.trans (le_mul_of_one_le_right (overLiquid_pos T).le f1)
    · rcases le_total T 250.16 with k | k
      · have l := liquidPart_cold (w := 23) (by norm_num) (k.trans (by norm_num))
        simpa [overMixed, l] using le_mul_of_one_le_right i0.le f1
      · have : 1.268 ≤ 2.583 - 0.0048116 * T := by linarith
        nlinarith [overLiquid_le k]
  have key : min (1 / 2) (c.e₀ * overMixed 23 T / c.p) ≤ c.koop T := by
    refine le_min ?_ (min_le_min_left _ (by gcongr))
    rcases le_total (1 / 2) (c.e₀ * overPure T / c.p) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      refine (min_le_right _ _).trans ?_
      rw [div_mul_eq_mul_div, mul_assoc]
      gcongr
  have := humidity_mono hc.r_nonneg hc.r_lt
    (le_min (by norm_num) (div_nonneg (mul_pos he (overMixed_pos 23 T)).le hp.le)) key
    ((min_le_right _ _).trans (min_le_left _ _))
  rw [inClear]
  change _ ≤ (_ + _) / 2
  have e : c.inCloud T = humidity c.r (min (1 / 2) (c.e₀ * overMixed 23 T / c.p)) := rfl
  linarith

theorem one_le_correction (hc : c.Valid) : 1 ≤ c.correction T := by
  have ⟨l0, l1⟩ := liquidPart_mem 23 T
  have := hc.Lv_nonneg
  have := hc.Ls_nonneg
  have := (inCloud_pos (T := T) hc).le
  have : 0 ≤ 1 - liquidPart 23 T := by linarith
  have : 0 ≤ 1 - c.r * min (1 / 2) (c.e₀ * overMixed 23 T / c.p) := by
    nlinarith [min_le_left (1 / 2) (c.e₀ * overMixed 23 T / c.p), hc.r_lt, hc.r_nonneg]
  have : (0 : ℝ) ≤ 17.502 * (273.16 - 32.19) * c.Lv / (T - 32.19) ^ 2 := by
    have : (0 : ℝ) ≤ 17.502 * (273.16 - 32.19) := by norm_num
    positivity
  have : (0 : ℝ) ≤ 22.587 * (273.16 - -0.7) * c.Ls / (T - -0.7) ^ 2 := by
    have : (0 : ℝ) ≤ 22.587 * (273.16 - -0.7) := by norm_num
    positivity
  rw [correction]
  exact le_add_of_nonneg_right (by positivity)

/-- **The cloudy area does not shrink, and stays at most the whole area.** -/
theorem newCloud_mem (hc : c.Valid) (ha : a ≤ 1) :
    0 ≤ c.newCloud ε q a T ∧ a + c.newCloud ε q a T ≤ 1 := by
  have ⟨l0, l1⟩ := liquidPart_mem 23 T
  have f0 : 0 ≤ liquidPart 23 T + (1 - liquidPart 23 T) * c.s := by nlinarith [hc.s_nonneg]
  have f1 : liquidPart 23 T + (1 - liquidPart 23 T) * c.s ≤ 1 := by nlinarith [hc.s_le]
  rw [newCloud]
  split_ifs
  · exact ⟨mul_nonneg (by linarith) f0, by nlinarith⟩
  · exact ⟨le_rfl, by linarith⟩

theorem bound_anti (hc : c.Valid) (hT : 160 ≤ T) (hT' : T ≤ 328) {a' : ℝ} (h : a ≤ a') :
    c.bound a' T ≤ c.bound a T := by
  rw [bound, bound]
  nlinarith [satur_le_inClear hc hT hT']

theorem bound_pos (hc : c.Valid) (hT : 160 ≤ T) (hT' : T ≤ 328) (ha : a ≤ 1) : 0 < c.bound a T := by
  have := bound_anti hc hT hT' ha
  have e : c.bound 1 T = c.inCloud T := by simp [bound]
  linarith [inCloud_pos (T := T) hc]

/-- **Cloud never becomes vapour here.** -/
theorem condensed_nonneg (hc : c.Valid) (hε : 0 ≤ ε) (hT : 160 ≤ T) (hT' : T ≤ 328) (ha : a ≤ 1) :
    0 ≤ c.condensed ε q a T := by
  rw [condensed]
  split_ifs with h
  · have : 0 < q - c.bound a T := (lt_max_iff.1 h).elim hε.trans_lt fun h => absurd h hε.not_gt
    have := bound_anti hc hT hT' (le_add_of_nonneg_right (a := a) (newCloud_mem (ε := ε) (q := q) (T := T) hc ha).1)
    exact div_nonneg (by linarith) (zero_le_one.trans (one_le_correction hc))
  · exact le_max_right _ _

/-- **What is taken from vapour leaves at least the bound for the new cloudy area**, if there is any change. -/
theorem condensed_le (hc : c.Valid) (hε : 0 ≤ ε) (hT : 160 ≤ T) (hT' : T ≤ 328) (ha : a ≤ 1) :
    min q (c.bound (a + c.newCloud ε q a T) T) ≤ q - c.condensed ε q a T := by
  rw [condensed]
  split_ifs with h
  · have : 0 < q - c.bound a T := (lt_max_iff.1 h).elim hε.trans_lt fun h => absurd h hε.not_gt
    have := bound_anti hc hT hT' (le_add_of_nonneg_right (a := a) (newCloud_mem (ε := ε) (q := q) (T := T) hc ha).1)
    have := div_le_self (show 0 ≤ q - c.bound (a + c.newCloud ε q a T) T by linarith)
      (one_le_correction (T := T) hc)
    exact (min_le_right _ _).trans (by linarith)
  · rw [newCloud, ite_eq_right h, add_zero]
    rcases le_total (q - c.bound a T) 0 with k | k
    · rw [max_eq_right k]
      exact (min_le_left _ _).trans (by linarith)
    · rw [max_eq_left k]
      exact (min_le_right _ _).trans (by linarith)

/-- Above 0 °C the bound is the same in cloud and in clear air. -/
theorem bound_warm (hc : c.Valid) (hT : 273.16 < T) (hT' : T ≤ 328) : c.bound a T = c.inCloud T := by
  have m : overMixed 23 T = overLiquid T := overMixed_warm (by norm_num) hT.le
  have x : 0 ≤ min (1 / 2) (c.e₀ * overLiquid T / c.p) :=
    le_min (by norm_num) (div_nonneg (mul_pos hc.e₀_pos (overLiquid_pos T)).le hc.p_pos.le)
  have k : c.koop T = min (1 / 2) (c.e₀ * overMixed 23 T / c.p) := by
    rw [koop, overPure, ite_eq_left hT, m]
    exact min_eq_right (le_mul_of_one_le_right x (by linarith))
  have : humidity c.r (c.koop T) = c.inCloud T := by rw [k, inCloud, satur, saturationHumidity]
  rw [bound, inClear, this]
  ring

/-- `check_warm` where the cap on the vapour pressure does not act. -/
theorem check_warm_uncapped (hc : c.Valid) (hε : 0 ≤ ε) (ha : a ≤ 1) (hT : 273.16 < T) (hT' : T ≤ 328)
    (h : T + c.addHeat ε q a T ≤ 328) (hp : c.e₀ * overMixed 23 (T + c.addHeat ε q a T) / c.p ≤ 1 / 2) :
    q + c.addVapour ε q a T ≤ c.inCloud (T + c.addHeat ε q a T) := by
  have l := liquidPart_warm (w := 23) (by norm_num) hT.le
  have hr := hc.r_nonneg
  have he := hc.e₀_pos
  have hp0 := hc.p_pos
  have c0 := condensed_nonneg (q := q) hc hε (by linarith) hT' ha
  have heat : c.addHeat ε q a T = c.Lv * c.condensed ε q a T := by simp [addHeat, l]
  have d0 : 0 ≤ c.Lv * c.condensed ε q a T := mul_nonneg hc.Lv_nonneg c0
  rw [show c.addVapour ε q a T = -c.condensed ε q a T from rfl]
  rw [heat] at h hp ⊢
  have l' := liquidPart_warm (w := 23) (by norm_num) (show 273.16 ≤ T + c.Lv * c.condensed ε q a T by linarith)
  have mono : c.inCloud T ≤ c.inCloud (T + c.Lv * c.condensed ε q a T) :=
    satur_mono (by norm_num) hr hc.r_lt he hp0 (by linarith) (by linarith)
  by_cases k : ε < max (q - c.bound a T) 0
  · have e : c.condensed ε q a T * c.correction T = q - c.inCloud T := by
      rw [condensed, ite_eq_left k, bound_warm hc hT hT', div_mul_cancel₀]
      linarith [one_le_correction (T := T) hc]
    generalize c.condensed ε q a T = z at *
    have t := growth_tangent (c := 17.502) (b := 32.19) (T := T) (by linarith) d0 (by linarith)
    have m : overMixed 23 T = growth 17.502 32.19 T := by simp [overMixed, l, overLiquid]
    have m' : overMixed 23 (T + c.Lv * z) = growth 17.502 32.19 (T + c.Lv * z) := by simp [overMixed, l', overLiquid]
    have g0 : 0 < growth 17.502 32.19 T := exp_pos _
    rw [inCloud, satur, saturationHumidity, min_eq_right hp]
    rw [m'] at hp ⊢
    set G := growth 17.502 32.19 T
    set u : ℝ := 17.502 * (273.16 - 32.19) / (T - 32.19) ^ 2 with hu
    have u0 : 0 ≤ u := div_nonneg (by norm_num) (sq_nonneg _)
    have x1 : c.e₀ * G / c.p + c.e₀ * G / c.p * (u * (c.Lv * z)) ≤ c.e₀ * growth 17.502 32.19 (T + c.Lv * z) / c.p := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t he.le) hp0.le
      refine le_trans (le_of_eq ?_) this
      ring
    have x0 : 0 ≤ c.e₀ * G / c.p := by positivity
    have s0 : 0 ≤ c.e₀ * G / c.p * (u * (c.Lv * z)) := by positivity
    have cap : min (1 / 2) (c.e₀ * overMixed 23 T / c.p) = c.e₀ * G / c.p := by
      rw [m]
      exact min_eq_right (by linarith)
    refine le_trans ?_ (humidity_mono hr hc.r_lt (add_nonneg x0 s0) x1 hp)
    refine le_trans (le_of_eq ?_) (humidity_tangent hr (by nlinarith [hc.r_lt]) (by nlinarith [hc.r_lt]))
    have i : c.inCloud T = humidity c.r (c.e₀ * G / c.p) := by rw [inCloud, satur, saturationHumidity, cap]
    have cor : c.correction T = 1 + humidity c.r (c.e₀ * G / c.p) * (1 / (1 - c.r * (c.e₀ * G / c.p))) * (u * c.Lv) := by
      rw [correction, cap, l, i, hu]
      ring
    rw [cor, i] at e
    rw [humidity] at e ⊢
    linear_combination -e
  · have e : c.condensed ε q a T = max (q - c.bound a T) 0 := by rw [condensed, ite_eq_right k]
    have := le_max_left (q - c.bound a T) 0
    rw [← e, bound_warm hc hT hT'] at this
    linarith

/-- **Above 0 °C no supersaturation is left**: vapour is at most the saturation value at the new temperature. The last
hypothesis says that there was not more vapour than saturation humidity can ever be, about 0.7. -/
theorem check_warm (hc : c.Valid) (hε : 0 ≤ ε) (ha : a ≤ 1) (hT : 273.16 < T) (hT' : T ≤ 328)
    (h : T + c.addHeat ε q a T ≤ 328) (hq : q ≤ humidity c.r (1 / 2)) :
    q + c.addVapour ε q a T ≤ c.inCloud (T + c.addHeat ε q a T) := by
  rcases le_total (c.e₀ * overMixed 23 (T + c.addHeat ε q a T) / c.p) (1 / 2) with k | k
  · exact check_warm_uncapped hc hε ha hT hT' h k
  · have := condensed_nonneg (q := q) hc hε (by linarith) hT' ha
    rw [inCloud, satur, saturationHumidity, min_eq_left k, addVapour]
    linarith

end Layer

end Bjerknes.Physics

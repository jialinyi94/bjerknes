module

public import Bjerknes.Physics.PowerLaw

/-!
# Ice crystals and snow that grow from vapour in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1), sections 4.5 (by default with `IDEPICE = 1`) and 4.7.

**Ice crystals** grow below -5 °C where there are cloud droplets. The program takes what they gain from the droplets,
not from the vapour, as vapour in a cloud of droplets is held at saturation over liquid water. All crystals have the
same size, and each gains mass in proportion to it, so the ice `m` per kg of cloudy air grows by `a * m ^ (1 / 3)`.
The program starts from the ice at the start of the scheme, or from new crystals of 1e-12 kg each if that is more.
* `grownIce_hasDerivAt`, `grownIce_zero`: **the formula in the program is the exact solution**, if 0.666 in the code
  is read as 2/3. So where crystals and droplets are together and `a` is fixed, one long step gives the same as many
  short ones (`grownIce_add`). **This is not so for the whole layer**: the program applies the growth to 65 % of the
  cloud, and to less near its top, and starts the next step from the mean. We computed, but did not prove, that a long
  step then gives more: with 65 %, 0.01 g of ice per kg, -10 °C and 700 hPa, 12 % more in one step of 3600 s than in
  many.
* `lt_rounded`: with 0.666 as it stands, the formula still never decreases the ice. But `m ^ 0.999` takes the place of
  `m`, so this formula alone would give 1.2 % more at 0.01 g per kg even with a rate of zero. This adds up over many
  short steps. The growth is usually much larger: in the example above, the formula gives 2.4 times `m` after 900 s.
* `le_grownIce`: the same with 2/3.
* `iceGrowth_mem`: no more droplets are used than there are. The program first takes the smaller of the growth and the
  droplets, and then a part of it near the top of the cloud (`topFactor_mem`).

**Snow** that is there grows from vapour below 0 °C where the layer is above saturation, here that over mixed liquid
and ice.
* `snowGrowth_keeps_saturation`: what it takes does not bring the layer below saturation, after the warming, to first
  order in the change of temperature, if the warming raises the humidity at saturation by no more than the limit
  assumes (`k' ≤ k`). **The program does not quite meet this**: the limit has the latent heat of mixed liquid and ice,
  and the warming that of ice, which is larger between -23 °C and 0 °C. Where the limit acts, the layer then ends
  slightly below saturation; `BjerknesTest` has an example with made-up numbers.

The rates `a` and `r` are empirical; here they are any number that is not negative. Each statement is about one
process alone and in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

variable {a m t t' b w f i d r k k' s q : ℝ}

/-- `ZINEW`: the ice per kg of cloudy air after the time `t`. `a` is `ZCVDS`. -/
noncomputable def grownIce (a m t : ℝ) : ℝ := powerLaw (2 / 3) a m t

/-- The factor near the top of the cloud: `i` is `ZINFACTOR`, which grows with the number of crystals, and `d` is 1/2
plus the distance from the top divided by 500 m. The program counts this distance as 0 in the top layer. -/
noncomputable def topFactor (i d : ℝ) : ℝ := min (i + (1 - i) * d) 1

/-- `ZDEPOS`: the droplets that become ice. `b` is the cloud cover times the part of it where droplets and ice are
together, `w` the droplets in the layer, and `f` the factor near the top. -/
noncomputable def iceGrowth (b a m t w f : ℝ) : ℝ := min (max (b * (grownIce a m t - m)) 0) w * f

/-- `ZPSDEP`: the vapour that becomes snow. `r` is the rate times the step, `s` the humidity at saturation, and `k` is
`ZCORQSMIX`, 1 plus the increase of the humidity at saturation per amount, from warming by the mixed latent heat. -/
noncomputable def snowGrowth (r k s q : ℝ) : ℝ := min r (q - s) / k

theorem grownIce_zero (hm : 0 ≤ m) : grownIce a m 0 = m := powerLaw_zero (by norm_num) hm

/-- **The program's formula is the exact solution.** -/
theorem grownIce_hasDerivAt (ha : 0 ≤ a) (hm : 0 < m) (ht : 0 ≤ t) :
    HasDerivAt (grownIce a m) (a * grownIce a m t ^ (1 / 3 : ℝ)) t := by
  have h := powerLaw_hasDerivAt (s := 2 / 3) (a := a) (y := m) (t := t) (by norm_num) (by positivity)
  rwa [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num] at h

/-- **Two steps are one long step.** -/
theorem grownIce_add (ha : 0 ≤ a) (hm : 0 ≤ m) (ht : 0 ≤ t) : grownIce a (grownIce a m t) t' = grownIce a m (t + t') :=
  powerLaw_add (by norm_num) (by positivity)

theorem le_grownIce (ha : 0 ≤ a) (hm : 0 ≤ m) (ht : 0 ≤ t) : m ≤ grownIce a m t :=
  calc m = grownIce a m 0 := (grownIce_zero hm).symm
    _ ≤ grownIce a m t := by
      unfold grownIce powerLaw
      gcongr

/-- **The formula with the rounded exponent gives more ice than before**, also with a rate of zero. -/
theorem lt_rounded (ha : 0 ≤ a) (hm : 0 < m) (hm' : m < 1) (ht : 0 ≤ t) :
    m < (0.666 * a * t + m ^ (0.666 : ℝ)) ^ (1.5 : ℝ) :=
  calc m < m ^ (0.666 * 1.5 : ℝ) := self_lt_rpow_of_lt_one hm hm' (by norm_num)
    _ = (m ^ (0.666 : ℝ)) ^ (1.5 : ℝ) := rpow_mul hm.le _ _
    _ ≤ _ := rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) (by norm_num)

theorem topFactor_mem (hi : 0 ≤ i) (hi' : i ≤ 1) (hd : 0 ≤ d) : 0 ≤ topFactor i d ∧ topFactor i d ≤ 1 :=
  ⟨le_min (add_nonneg hi (mul_nonneg (by linarith) hd)) zero_le_one, min_le_right _ _⟩

/-- No more droplets become ice than there are. -/
theorem iceGrowth_mem (hw : 0 ≤ w) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    0 ≤ iceGrowth b a m t w f ∧ iceGrowth b a m t w f ≤ w := by
  have h : 0 ≤ min (max (b * (grownIce a m t - m)) 0) w := le_min (le_max_right _ _) hw
  exact ⟨mul_nonneg h hf, (mul_le_of_le_one_right h hf').trans (min_le_right _ _)⟩

theorem snowGrowth_nonneg (hr : 0 ≤ r) (hk : 0 < k) (h : s ≤ q) : 0 ≤ snowGrowth r k s q :=
  div_nonneg (le_min hr (sub_nonneg.2 h)) hk.le

/-- **Snow that grows does not bring the layer below saturation**, if the humidity at saturation rises by at most
`k - 1` per amount. `k'` stands for `k` with the latent heat that warms the air. -/
theorem snowGrowth_keeps_saturation (hr : 0 ≤ r) (hk : 0 < k) (h : s ≤ q) (hk' : k' ≤ k) :
    s + (k' - 1) * snowGrowth r k s q ≤ q - snowGrowth r k s q := by
  have h1 : snowGrowth r k s q * k ≤ q - s := by
    rw [snowGrowth, div_mul_cancel₀ _ hk.ne']
    exact min_le_right _ _
  have h2 := mul_le_mul_of_nonneg_left hk' (snowGrowth_nonneg hr hk h)
  linarith

end Bjerknes.Physics

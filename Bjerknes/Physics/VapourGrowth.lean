module

public import Bjerknes.Physics.PowerLaw

/-!
# Ice crystals and snow that grow from vapour in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1), sections 4.5 (by default with `IDEPICE = 1`) and 4.7.

**Ice crystals** grow below -5 °C where there are cloud droplets. The program takes what they gain from the droplets, not
from the vapour, as vapour in a cloud of droplets is held at saturation over liquid water. All crystals are equal, and
each gains mass in proportion to its size, so the ice `m` per kg of cloudy air grows by `a * m ^ (1 / 3)`.
* `grownIce_hasDerivAt`, `grownIce_zero`: **the formula in the program is the exact solution**, if 0.666 in the code is
  read as 2/3. So for this process alone a long step gives the same as many short ones (`grownIce_add`), before the
  limits and with `a` held fixed.
* `lt_rounded`: with 0.666 as it stands, the program gives `m ^ 0.999` where the rate is zero, which is more than `m`.
  For 0.01 g of ice per kg this is 1.2 % more in each step, whatever its length. It only happens where there are
  droplets. The growth itself is usually much larger: at -10 °C and 700 hPa, this ice grows to 2.4 times as much in
  900 s.
* `le_grownIce`: the ice does not decrease.
* `iceGrowth_mem`: no more droplets are used than there are. The program first takes the smaller of the growth and the
  droplets, and then a part of it near the top of the cloud (`topFactor_mem`).

**Snow** grows from vapour below 0 °C where the layer is above saturation.
* `snowGrowth_keeps_saturation`: what it takes does not bring the layer below saturation, after the warming, to first
  order in the change of temperature.

The rates `a` and `r` are empirical; here they are any number that is not negative. Each statement is about one process
alone and in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

variable {a m t t' b w f i d r k s q : ℝ}

/-- `ZINEW`: the ice per kg of cloudy air after the time `t`. `a` is `ZCVDS`. -/
noncomputable def grownIce (a m t : ℝ) : ℝ := powerLaw (2 / 3) a m t

/-- The factor near the top of the cloud: `i` is `ZINFACTOR`, which grows with the number of crystals, and `d` is 1/2
plus the distance from the top divided by 500 m. -/
noncomputable def topFactor (i d : ℝ) : ℝ := min (i + (1 - i) * d) 1

/-- `ZDEPOS`: the droplets that become ice. `b` is the cloud cover times the part of it where droplets and ice are
together, `w` the droplets in the layer, and `f` the factor near the top. -/
noncomputable def iceGrowth (b a m t w f : ℝ) : ℝ := min (max (b * (grownIce a m t - m)) 0) w * f

/-- `ZPSDEP`: the vapour that becomes snow. `r` is the rate times the step, `s` the humidity at saturation, and `k` is
`ZCORQSMIX`, 1 plus the increase of the humidity at saturation per amount that comes from the warming. -/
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

/-- **The rounded exponent adds ice** where the rate is zero. -/
theorem lt_rounded (hm : 0 < m) (hm' : m < 1) : m < (0.666 * 0 * t + m ^ (0.666 : ℝ)) ^ (1.5 : ℝ) := by
  rw [mul_zero, zero_mul, zero_add, ← rpow_mul hm.le]
  exact self_lt_rpow_of_lt_one hm hm' (by norm_num)

theorem topFactor_mem (hi : 0 ≤ i) (hi' : i ≤ 1) (hd : 0 ≤ d) : 0 ≤ topFactor i d ∧ topFactor i d ≤ 1 :=
  ⟨le_min (add_nonneg hi (mul_nonneg (by linarith) hd)) zero_le_one, min_le_right _ _⟩

/-- No more droplets become ice than there are. -/
theorem iceGrowth_mem (hw : 0 ≤ w) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    0 ≤ iceGrowth b a m t w f ∧ iceGrowth b a m t w f ≤ w := by
  have h : 0 ≤ min (max (b * (grownIce a m t - m)) 0) w := le_min (le_max_right _ _) hw
  exact ⟨mul_nonneg h hf, (mul_le_of_le_one_right h hf').trans (min_le_right _ _)⟩

/-- **Snow that grows does not bring the layer below saturation.** -/
theorem snowGrowth_keeps_saturation (hk : 0 < k) : s + (k - 1) * snowGrowth r k s q ≤ q - snowGrowth r k s q := by
  have h : snowGrowth r k s q * k ≤ q - s := by
    rw [snowGrowth, div_mul_cancel₀ _ hk.ne']
    exact min_le_right _ _
  linarith

end Bjerknes.Physics

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cloud cover that convection changes in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) computes the new cloud cover of a layer in 5.1 from the old one.
Two terms come from convection. Air that leaves the updraught brings new cloud (3.2). And as air rises in the
updraught, the air around it sinks and carries cloud from the layer above into this layer, and from this layer to the
one below (3.3). In units of the mass of the layer, per step:
* `d` leaves the updraught into the layer;
* `m` sinks into the layer from above, where the new cover is `a'`;
* `s` sinks out of the layer. This part is implicit.

So the new cover is `(a + d + m * a') / (1 + s)` (`cover`). The program also subtracts the erosion of the edges
(`CloudErosion`) in the numerator. If all the water that sinks into the layer evaporates, it leaves out `m * a'`. Both
only make the cover smaller. Then it cuts the cover at 1, and sets it to 0 below 1e-8 (`newCover`).
* `newCover_mem`: the result is between 0 and 1, whatever the terms are.

**Is the cut at 1 needed?** The updraught gains `s + n` from below and from the side, where `n` enters it from the
layer, and loses `m` to the layer above and `d` to this one. So `m + d = s + n`.
* `cover_le_one`: **if no air enters the updraught from the layer, the cover stays at most 1 without the cut.** In
  most layers of the data below some air enters.
* `cover_le`: in general it is at most `1 + n / (1 + s)`. A layer with full cover below another one gets exactly this
  (`cover_full`). The reason is that the cloud scheme takes no cloud away with the air that enters the updraught. If
  it did, with `s + n` in place of `s`, the cover would stay at most 1 by `cover_le_one`.

In the data of `ecmwf-ifs/dwarf-p-cloudsc`, with 3600 s, `cover` is above 1 in 22 of 1389 points with convection.
Without `m * a'` where the water evaporates, it is above 1 in one of them, by 0.3 %, and with erosion in none of the
22. We computed this, but did not prove it. The data have no deep convection.

**Cloud water** is carried by convection with the same formula, with water in place of cover, if evaporation, falling
and the other processes are left out.
* `inCloud_mem`: the water per kg of cloudy air stays between the smallest and the largest value of the three sources.
  This is before the cut: the program does not reduce the water where it cuts the cover.

The balance is that of the updraught in `cuascn.F90`. Later steps can change it: `cumastrn.F90` can change `d` alone,
and if `RMFADVW` is not 0, the default, `m` and `s` are reduced and `d` is not. The program also adds the downdraught,
which is not treated here, and takes `m` and `s` as 0 where the sum is negative. The statements are about these terms
alone, in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {a a' d m s n ε c l l' k b B : ℝ}

/-- The new cloud cover from the terms of convection, before the cut. Also the new cloud water, with water for cover. -/
noncomputable def cover (a d m a' s : ℝ) : ℝ := (a + d + m * a') / (1 + s)

/-- `ZANEW` in 5.1. `c` is `ZSOLAC`, `s` is `ZSOLAB` and `ε` is `RAMIN`. -/
noncomputable def newCover (ε a c s : ℝ) : ℝ :=
  if min ((a + c) / (1 + s)) 1 < ε then 0 else min ((a + c) / (1 + s)) 1

/-- **The new cloud cover is between 0 and 1.** -/
theorem newCover_mem (hε : 0 ≤ ε) : 0 ≤ newCover ε a c s ∧ newCover ε a c s ≤ 1 := by
  unfold newCover
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨hε.trans (not_lt.1 h), min_le_right _ _⟩

/-- A layer with full cover below another one: the cover grows by what enters the updraught. -/
theorem cover_full (hs : 0 ≤ s) (h : m + d = s + n) : cover 1 d m 1 s = 1 + n / (1 + s) := by
  have : 1 + s ≠ 0 := by positivity
  rw [cover, show 1 + d + m * 1 = 1 + s + n by linarith, add_div, div_self this]

/-- **The cover exceeds 1 by at most what enters the updraught, divided by `1 + s`.** -/
theorem cover_le (ha : a ≤ 1) (ha' : a' ≤ 1) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : m + d = s + n) :
    cover a d m a' s ≤ 1 + n / (1 + s) := by
  rw [← cover_full hs h]
  unfold cover
  gcongr

/-- **If no air enters the updraught, the cut at 1 is not needed.** -/
theorem cover_le_one (ha : a ≤ 1) (ha' : a' ≤ 1) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : m + d ≤ s) :
    cover a d m a' s ≤ 1 :=
  (cover_le (n := m + d - s) ha ha' hm hs (by ring)).trans
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by positivity)))

/-- **The water per kg of cloudy air stays in the range of its sources.** `l`, `k` and `l'` are the water of the layer,
of the air that leaves the updraught and of the layer above, each at least `b` and at most `B` times the cover. -/
theorem inCloud_mem (hm : 0 ≤ m) (hs : 0 ≤ s) (h : b * a ≤ l ∧ l ≤ B * a) (hd : b * d ≤ k ∧ k ≤ B * d)
    (h' : b * a' ≤ l' ∧ l' ≤ B * a') :
    b * cover a d m a' s ≤ cover l k m l' s ∧ cover l k m l' s ≤ B * cover a d m a' s := by
  have h1 := mul_le_mul_of_nonneg_left h'.1 hm
  have h2 := mul_le_mul_of_nonneg_left h'.2 hm
  simp only [cover, ← mul_div_assoc]
  constructor <;> gcongr <;> linarith [h.1, h.2, hd.1, hd.2]

end Bjerknes.Physics

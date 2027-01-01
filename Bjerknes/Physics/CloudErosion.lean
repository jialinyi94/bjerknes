module

public import Bjerknes.Physics.PrecipitationEvaporation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erosion of cloud edges in the cloud scheme

Turbulence mixes cloud with drier air around it, and some of the cloud evaporates. `CLOUDSC`
(`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) computes this in section 3.4, by default with `ITURBEROSION = 3`.

* `mixed_eq`: the code multiplies by the clear part of the layer and by how far the air there is from saturation. **The
  product is how far the mean humidity is from saturation**, unless the cloud covers all but 1e-14 of the layer. So
  before the limits, what evaporates is proportional to the cloud cover and to this distance, and the clear part drops
  out. In a layer that is covered completely there is no erosion (`mixed_overcast`).
* `environment_neg_iff`: the humidity outside the cloud that this implies is negative when the mean humidity is less
  than the cloud cover times the humidity at saturation. The code does not exclude this.
* `erosion_mem`, `erosion_le_limit`: no more evaporates than there is, nor more than brings the layer to saturation,
  with the latent heat of mixed liquid and ice. With the default settings only the largest of the rates, that near
  shallow or mid-level convection, can reach this limit in a step of 3600 s.
* `area_mem_erosion`, `inCloud_le`: where the cloud covers at least 1 % of the layer, erosion removes at most half of
  the cover, and does not increase the water per area of cloud. **If all the water evaporates, half of the cover
  remains** (`area_dry`). The program removes cloud without water when it next starts the scheme.

The limit of saturation, `ZEVAPLIMMIX`, takes the humidity from the start of the scheme. With the default settings two
other amounts have the same limit: in 3.3, the evaporation of liquid and of ice that sink around convection. Rain and
snow have their own limits from the same humidity (`PrecipitationEvaporation`).
* `together_le`: `n` such amounts leave the layer above saturation by at most `n - 1` times its distance from
  saturation at the start, after the cooling, to first order in the change of temperature. **The bound is reached**
  if each is at its limit (`together_eq`). So each alone stops at saturation (`n = 1`), but not all together. The check
  at the end of the scheme (`SupersaturationCheck`) condenses this again above 0 °C. Below, it allows some
  supersaturation outside the cloud, so part or all of it can remain.

The rate and the factors by which convection increases it are empirical; here they are any number that is not negative.
The stochastic perturbation of the rate, off by default, only changes this number. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ε m a b k s q w e : K}

/-- The clear part of the layer times `ZE`, how far the air there is from saturation. -/
def mixed (ε a s q : K) : K := (1 - a) * max (s - environment ε a s q) 0

/-- `ZEVAPLIMMIX`: the amount whose evaporation brings the layer to saturation. `k` is `ZCORQSMIX`, 1 plus the decrease
of the humidity at saturation per evaporated amount that comes from the cooling. -/
def evaporationLimit (k s q : K) : K := max ((s - q) / k) 0

/-- `ZLEROS`: what evaporates of the liquid and ice `w`. `b` is the rate times the step times 0.333. -/
def erosion (ε a b k s q w : K) : K := min (min (a * b * mixed ε a s q) (evaporationLimit k s q)) w

/-- The cloud cover less `ZAEROS`, when `e` of the water `w` evaporates. `w / max a m` is `ZLICLD`, with `m` = 0.01. -/
def areaAfterErosion (m a w e : K) : K := a - 1 / 2 * e / (w / max a m)

section Rate

/-- **The clear part of the layer drops out.** -/
theorem mixed_eq (hε : 0 < ε) (ha : ε ≤ 1 - a) : mixed ε a s q = max (s - q) 0 := by
  have h : 0 < 1 - a := hε.trans_le ha
  rw [mixed, environment, max_eq_right ha, mul_max_of_nonneg _ _ h.le, mul_zero]
  congr 1
  field_simp
  ring

omit [IsStrictOrderedRing K] in
theorem mixed_overcast : mixed ε 1 s q = 0 := by simp [mixed]

/-- **The humidity outside the cloud can be negative.** -/
theorem environment_neg_iff (hε : 0 < ε) : environment ε a s q < 0 ↔ q < a * s := by
  rw [environment, div_lt_iff₀ (lt_max_of_lt_left hε), zero_mul, sub_neg]

theorem mixed_nonneg (ha : a ≤ 1) : 0 ≤ mixed ε a s q := mul_nonneg (by linarith) (le_max_right _ _)

/-- No more evaporates than there is. -/
theorem erosion_mem (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    0 ≤ erosion ε a b k s q w ∧ erosion ε a b k s q w ≤ w :=
  ⟨le_min (le_min (mul_nonneg (by positivity) (mixed_nonneg ha')) (le_max_right _ _)) hw, min_le_right _ _⟩

omit [IsStrictOrderedRing K] in
theorem erosion_le_limit : erosion ε a b k s q w ≤ evaporationLimit k s q := (min_le_left _ _).trans (min_le_right _ _)

end Rate

section Area

private theorem area_eq_mul (ha : 0 < a) (hm : m ≤ a) (hw : 0 < w) :
    areaAfterErosion m a w e = a * (1 - e / w / 2) := by
  rw [areaAfterErosion, max_eq_left hm]
  field_simp

/-- **At most half of the cloud cover goes.** -/
theorem area_mem_erosion (ha : 0 < a) (hm : m ≤ a) (hw : 0 < w) (he : 0 ≤ e) (he' : e ≤ w) :
    a / 2 ≤ areaAfterErosion m a w e ∧ areaAfterErosion m a w e ≤ a := by
  have h : e / w ≤ 1 := (div_le_one hw).2 he'
  have h' : 0 ≤ e / w := by positivity
  rw [area_eq_mul ha hm hw]
  constructor <;> nlinarith

/-- **Half of it remains when all the water evaporates.** -/
theorem area_dry (ha : 0 < a) (hm : m ≤ a) (hw : 0 < w) : areaAfterErosion m a w w = a / 2 := by
  rw [area_eq_mul ha hm hw, div_self hw.ne']
  ring

/-- The water per area of cloud does not increase. -/
theorem inCloud_le (ha : 0 < a) (hm : m ≤ a) (hw : 0 < w) (he : 0 ≤ e) (he' : e ≤ w) :
    (w - e) / areaAfterErosion m a w e ≤ w / a := by
  have h := (area_mem_erosion ha hm hw he he').1
  rw [div_le_div_iff₀ (by linarith) ha, area_eq_mul ha hm hw]
  have : w * (a * (1 - e / w / 2)) = a * (w - e / 2) := by field_simp
  rw [this]
  nlinarith

end Area

section Together

variable {ι : Type*} {t : Finset ι} {f : ι → K}

/-- **Several amounts with the same limit**: how far they can bring the layer above saturation. -/
theorem together_le (hk : 0 < k) (hq : q ≤ s) (hf : ∀ i ∈ t, f i ≤ evaporationLimit k s q) :
    q + ∑ i ∈ t, f i - (s - (k - 1) * ∑ i ∈ t, f i) ≤ (t.card - 1) * (s - q) := by
  have h := Finset.sum_le_card_nsmul t f _ hf
  have h' : k * evaporationLimit k s q = s - q := by
    rw [evaporationLimit, max_eq_left (div_nonneg (by linarith) hk.le), mul_div_cancel₀ _ hk.ne']
  rw [nsmul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left h hk.le
  rw [mul_left_comm, h'] at this
  linarith

/-- **The bound is reached.** -/
theorem together_eq (hk : 0 < k) (hq : q ≤ s) (hf : ∀ i ∈ t, f i = evaporationLimit k s q) :
    q + ∑ i ∈ t, f i - (s - (k - 1) * ∑ i ∈ t, f i) = (t.card - 1) * (s - q) := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul, evaporationLimit,
    max_eq_left (div_nonneg (by linarith) hk.le)]
  field_simp
  ring

end Together

end Bjerknes.Physics

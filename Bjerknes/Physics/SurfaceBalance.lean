module

public import Bjerknes.Physics.HeatDiffusion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Energy balance of the surface

`SURFSEB_CTL` (`surf/module/surfseb_ctl_mod.F90`, CY48R1.1) finds the skin temperature of each kind of surface in a
grid cell (a tile) and the fluxes between the surface and the lowest layer of the air. The skin is so thin that it
stores nothing: what it gets by radiation and from the air, it conducts down (`Balanced`). The fluxes depend on the
lowest layer after the step, and this layer depends on the mean fluxes, by the linear relations that `VDFDIFH` finds
(`HeatDiffusion.lean`). The program makes saturation and the longwave radiation linear in the temperature, and solves
everything together.
* `balanced_iff`: **the new skin temperature is the only one that balances the energy of the tile.**
* `new_iff`: **the program finds the only values of the lowest layer that fit the fluxes that they cause.**
* `new_eq_mixing`: these are the values that the mixing in the air gives for these fluxes, so **the two routines fit
  together**.
* `le_loss`, `loss_pos`, `one_le_det`: **the program never divides by zero, and the last determinant is at least 1**,
  if, where one tile evaporates and another sublimates, the difference of the latent heats matters less than radiation
  and conduction (`Regular.close`). Without this condition the determinant can be negative; an example with made-up numbers
  is in the tests. Whether the condition always holds in the model is not known.
* `sum_tiled`: at the end the program computes the longwave radiation of each tile again. **Over the cell it is then
  what the radiation scheme gave.**
* `sum_returned`: so the fluxes that the program returns do not add up to the heat conducted down that it returns
  (`PG0`). The difference is small where the mean skin temperature is close to the one that the radiation scheme used.
  The routines for soil, snow, ice and lakes take the fluxes, and `PG0` only goes to the output.

In the first step `SURFEXCDRIVER` also calls the routine, with a given lowest layer, so both slopes are zero.

The exchange coefficients, the factors for dry soil and plants (`PALPHAL`, `PALPHAS`) and the conductivity are given.
The routine also computes a conductivity, but then takes the given one. Here are the defaults `LELWDD`, `LELWTL` and a
heat capacity that does not depend on vapour (`RVTMP2 = 0`), for which `PSSH` is `PJS`. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {ι K : Type*} [Fintype ι] [Field K]

/-- What the energy balance of the surface needs. A grid cell has several kinds of surface, the tiles `i`. -/
structure SurfaceBalance (ι K : Type*) where
  /-- `PFRTI`: the part of the cell that the tile covers. -/
  share : ι → K
  /-- `PRHOCHU`: how strongly the air exchanges heat with the tile. -/
  heat : ι → K
  /-- `PRHOCQU`: the same for water. -/
  water : ι → K
  /-- `PALPHAL`: the factor for the water of the air. -/
  air : ι → K
  /-- `PALPHAS`: the factor for saturation at the skin. -/
  wet : ι → K
  /-- `PQSKM1M`: saturation at the old skin temperature. -/
  sat : ι → K
  /-- `PDQSDT`: how it changes with temperature. -/
  rise : ι → K
  /-- `PTSKM1M`: the old skin temperature. -/
  old : ι → K
  /-- `PSSKM1M / PTSKM1M`: static energy of the skin per temperature, the heat capacity of air. -/
  cp : ι → K
  /-- `PSSRFL`, without the part that passes through the plants: sunlight that the skin absorbs. -/
  sun : ι → K
  /-- `PLAMSK`: conductivity between the skin and what is below. -/
  conduct : ι → K
  /-- `PTSRF`: temperature below the skin. -/
  deep : ι → K
  /-- `ZLAM`: latent heat of evaporation, or of sublimation on ice and on snow that is not under trees. -/
  latent : ι → K
  /-- `PSLRFL`: net longwave radiation at the surface for the skin temperature `seen`. -/
  longwave : K
  /-- `PTSKRAD`: the mean skin temperature that the radiation scheme used. -/
  seen : K
  /-- Minus `ZDLWDT`: how much more the surface radiates per kelvin. -/
  emit : K
  /-- `PASL`: the lowest layer has the static energy `slopeS * J + baseS` for the mean flux of heat `J` into the ground
  (`PBSL`). -/
  slopeS : K
  /-- See `slopeS`. -/
  baseS : K
  /-- `PAQL`: the same for water, with `PBQL`. -/
  slopeQ : K
  /-- See `slopeQ`. -/
  baseQ : K

namespace SurfaceBalance

variable (b : SurfaceBalance ι K)

/-- How much more water leaves the tile per unit of static energy of the skin (minus `ZCJQ3`). -/
def dry (i : ι) : K := b.water i * b.wet i * b.rise i / b.cp i

/-- Minus `ZZ` in the loop over the tiles: how much more energy the skin loses per unit of its static energy. The
program divides by it. -/
def loss (i : ι) : K := (b.emit + b.conduct i) / b.cp i + b.heat i + b.latent i * b.dry i

/-- `ZDSS4`, times `loss`: the part that does not depend on the lowest layer. -/
def gain (i : ι) : K := b.sun i + b.longwave + b.emit * b.seen + b.conduct i * b.deep i
  - b.latent i * (b.water i * b.wet i * (b.sat i - b.rise i * b.old i))

/-- `PSSK`: the new static energy of the skin, if the lowest layer has the static energy `S` and the water `Q`. -/
def energy (S Q : K) (i : ι) : K :=
  (b.heat i * S + b.latent i * (b.water i * b.air i) * Q + b.gain i) / b.loss i

/-- `PTSK`: the new skin temperature. -/
def skin (S Q : K) (i : ι) : K := b.energy S Q i / b.cp i

/-- `PJS`, and by default `PSSH`: flux of heat into the ground for the skin temperature `T`. -/
def heatFlux (S T : K) (i : ι) : K := b.heat i * (S - b.cp i * T)

/-- `PJQ`: flux of water into the ground, with the saturation linear in the temperature. -/
def waterFlux (Q T : K) (i : ι) : K :=
  b.water i * (b.air i * Q - b.wet i * (b.sat i + b.rise i * (T - b.old i)))

/-- **What the skin gets by radiation and from the air, it conducts down.** -/
def Balanced (S Q T : K) (i : ι) : Prop :=
  b.sun i + (b.longwave - b.emit * (T - b.seen)) + b.heatFlux S T i + b.latent i * b.waterFlux Q T i
    = b.conduct i * (T - b.deep i)

variable {b}

omit [Fintype ι] in
/-- **The new skin temperature is the only one that balances the energy of the tile.** -/
theorem balanced_iff {S Q T : K} {i : ι} (hc : b.cp i ≠ 0) (hl : b.loss i ≠ 0) :
    b.Balanced S Q T i ↔ T = b.skin S Q i := by
  have e : b.loss i * b.cp i = b.emit + b.conduct i + b.heat i * b.cp i
      + b.latent i * (b.water i * b.wet i * b.rise i) := by
    rw [loss, dry]; field_simp
  rw [skin, energy, div_div, eq_div_iff (mul_ne_zero hl hc), e, Balanced, heatFlux, waterFlux, gain]
  constructor <;> intro h <;> linear_combination -h

variable (b)

/-- `ZEJS1`. The mean flux of heat is `heatS * S + heatQ * Q + heat0`. -/
def heatS : K := ∑ i, b.share i * (b.heat i - b.heat i * (b.heat i / b.loss i))
/-- `ZEJS2`. -/
def heatQ : K := ∑ i, b.share i * -(b.heat i * (b.latent i * (b.water i * b.air i) / b.loss i))
/-- `ZEJS4`. -/
def heat0 : K := ∑ i, b.share i * -(b.heat i * (b.gain i / b.loss i))

/-- `ZEJQ1`. The mean flux of water is `waterS * S + waterQ * Q + water0`. -/
def waterS : K := ∑ i, b.share i * -(b.dry i * (b.heat i / b.loss i))
/-- `ZEJQ2`. -/
def waterQ : K :=
  ∑ i, b.share i * (b.water i * b.air i - b.dry i * (b.latent i * (b.water i * b.air i) / b.loss i))
/-- `ZEJQ4`. -/
def water0 : K := ∑ i, b.share i *
  -(b.dry i * (b.gain i / b.loss i) + b.water i * b.wet i * (b.sat i - b.rise i * b.old i))

/-- `ZZ` at the end: the determinant of the two equations for the lowest layer. -/
def det : K := (1 - b.slopeS * b.heatS) * (1 - b.slopeQ * b.waterQ) - b.slopeQ * b.heatQ * (b.slopeS * b.waterS)

/-- `ZZ3`: the mean flux of heat, if the lowest layer has the values `baseS` and `baseQ`. -/
def restS : K := b.baseS * b.heatS + b.baseQ * b.heatQ + b.heat0
/-- `ZY3`: the same for water. -/
def restQ : K := b.baseS * b.waterS + b.baseQ * b.waterQ + b.water0

/-- `PSL`: the new static energy of the lowest layer. -/
def newS : K :=
  b.slopeS * ((b.slopeQ * b.heatQ * b.restQ + b.restS * (1 - b.slopeQ * b.waterQ)) / b.det) + b.baseS

/-- `PQL`: its new water. -/
def newQ : K :=
  b.slopeQ * ((b.restS * (b.slopeS * b.waterS) + (1 - b.slopeS * b.heatS) * b.restQ) / b.det) + b.baseQ

/-- The mean flux of heat into the ground, with the skin temperatures that balance the energy. -/
def meanHeat (S Q : K) : K := ∑ i, b.share i * b.heatFlux S (b.skin S Q i) i

/-- The mean flux of water. -/
def meanWater (S Q : K) : K := ∑ i, b.share i * b.waterFlux Q (b.skin S Q i) i

variable {b}

theorem meanHeat_eq (hc : ∀ i, b.cp i ≠ 0) (S Q : K) : b.meanHeat S Q = b.heatS * S + b.heatQ * Q + b.heat0 := by
  rw [meanHeat, heatS, heatQ, heat0, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [heatFlux, skin, mul_div_cancel₀ _ (hc i), energy]
  ring

theorem meanWater_eq (S Q : K) : b.meanWater S Q = b.waterS * S + b.waterQ * Q + b.water0 := by
  rw [meanWater, waterS, waterQ, water0, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [waterFlux, skin, dry, energy]
  ring

/-- **The program finds the only values of the lowest layer that fit the fluxes that they cause.** -/
theorem new_iff (hc : ∀ i, b.cp i ≠ 0) (hd : b.det ≠ 0) {S Q : K} :
    (S = b.slopeS * b.meanHeat S Q + b.baseS ∧ Q = b.slopeQ * b.meanWater S Q + b.baseQ) ↔ S = b.newS ∧ Q = b.newQ := by
  rw [meanHeat_eq hc, meanWater_eq]
  have e : b.det = _ := det.eq_1 b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · rw [newS, ← sub_eq_iff_eq_add, mul_div_assoc', eq_div_iff hd, e, restS, restQ]
      linear_combination (1 - b.slopeQ * b.waterQ) * h₁ + b.slopeS * b.heatQ * h₂
    · rw [newQ, ← sub_eq_iff_eq_add, mul_div_assoc', eq_div_iff hd, e, restS, restQ]
      linear_combination (1 - b.slopeS * b.heatS) * h₂ + b.slopeQ * b.waterS * h₁
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [newS, newQ, restS, restQ]; field_simp; rw [e]; ring
    · rw [newS, newQ, restS, restQ]; field_simp; rw [e]; ring

/-- `PSTR`: the net longwave radiation of a tile with the skin temperature `T i`, as the program returns it by default
(`LELWTL`). `e` is how much more the surface radiates per kelvin at the mean skin temperature. -/
def tiled (b : SurfaceBalance ι K) (e : K) (T : ι → K) (i : ι) : K :=
  b.longwave - e * (T i - ∑ j, b.share j * T j)

/-- **Over the cell the tiles get the longwave radiation that the radiation scheme computed**, for any `e`. -/
theorem sum_tiled (h : ∑ i, b.share i = 1) (e : K) (T : ι → K) :
    ∑ i, b.share i * b.tiled e T i = b.longwave := by
  have : ∀ i, b.share i * b.tiled e T i =
      b.share i * (b.longwave + e * ∑ j, b.share j * T j) - e * (b.share i * T i) := fun i => by rw [tiled]; ring
  rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← sum_mul, h, ← mul_sum]
  ring

/-- **The mixing in the air and the surface fit together.** `d` and `w` are the static energy and the water of
`HeatDiffusion.lean`, and `snow` is the evaporation of snow that the program knows before. If the surface gets the
linear relations of both, the lowest layer ends with the values that the mixing gives for the fluxes of the surface. -/
theorem new_eq_mixing {d w : HeatDiffusion K} {L : ℕ} {s snow : K} (hc : ∀ i, b.cp i ≠ 0) (hd : b.det ≠ 0)
    (h₁ : b.slopeS = d.slope L s) (h₂ : b.baseS = d.new L s 0 L)
    (h₃ : b.slopeQ = w.slope L s) (h₄ : b.baseQ = w.new L s snow L) :
    b.newS = d.new L s (b.meanHeat b.newS b.newQ) L ∧ b.newQ = w.new L s (b.meanWater b.newS b.newQ + snow) L := by
  obtain ⟨hS, hQ⟩ := (new_iff hc hd).2 ⟨rfl, rfl⟩
  rw [h₁, h₂] at hS
  rw [h₃, h₄] at hQ
  constructor
  · rw [← add_zero (b.meanHeat _ _), HeatDiffusion.new_last]; exact hS
  · rw [HeatDiffusion.new_last]; exact hQ

/-- **What the program returns does not balance exactly.** The fluxes of radiation, heat and water differ from the heat
conducted down by what the surface would radiate more at its new mean temperature than at the one that the radiation
scheme used. -/
theorem sum_returned (h : ∑ i, b.share i = 1) (e : K) {S Q : K} {T : ι → K} (hb : ∀ i, b.Balanced S Q (T i) i) :
    ∑ i, b.share i * (b.sun i + b.tiled e T i + b.heatFlux S (T i) i + b.latent i * b.waterFlux Q (T i) i) =
      ∑ i, b.share i * (b.conduct i * (T i - b.deep i)) + b.emit * (∑ i, b.share i * T i - b.seen) := by
  have h₁ := sum_tiled h e T
  have h₂ : ∑ i, b.share i * (b.longwave - b.emit * (T i - b.seen)) =
      b.longwave - b.emit * (∑ i, b.share i * T i - b.seen) := by
    have : ∀ i, b.share i * (b.longwave - b.emit * (T i - b.seen)) =
        b.share i * (b.longwave + b.emit * b.seen) - b.emit * (b.share i * T i) := fun i => by ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← sum_mul, h, ← mul_sum]
    ring
  have h₃ : ∑ i, b.share i * (b.sun i + b.tiled e T i + b.heatFlux S (T i) i + b.latent i * b.waterFlux Q (T i) i) =
      ∑ i, b.share i * (b.conduct i * (T i - b.deep i)) + ∑ i, b.share i * b.tiled e T i
        - ∑ i, b.share i * (b.longwave - b.emit * (T i - b.seen)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← hb i]; ring
  rw [h₃, h₁, h₂]
  ring

section Order

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The conditions under which the program does not divide by zero. -/
structure Regular (b : SurfaceBalance ι K) : Prop where
  share : ∀ i, 0 ≤ b.share i
  heat : ∀ i, 0 ≤ b.heat i
  water : ∀ i, 0 ≤ b.water i
  air : ∀ i, 0 ≤ b.air i
  wet : ∀ i, 0 ≤ b.wet i
  rise : ∀ i, 0 ≤ b.rise i
  cp : ∀ i, 0 < b.cp i
  conduct : ∀ i, 0 ≤ b.conduct i
  latent : ∀ i, 0 ≤ b.latent i
  emit : 0 < b.emit
  slopeS : b.slopeS ≤ 0
  slopeQ : b.slopeQ ≤ 0
  /-- Where one tile evaporates and another sublimates: for one kelvin the difference of the latent heats matters no
  more than radiation and conduction. -/
  close : ∀ i j, b.share i ≠ 0 → b.share j ≠ 0 →
    (b.latent i - b.latent j) * (b.water j * b.wet j * b.rise j) ≤ b.emit + b.conduct j

omit [Fintype ι] in
theorem dry_nonneg (h : b.Regular) (i : ι) : 0 ≤ b.dry i :=
  div_nonneg (mul_nonneg (mul_nonneg (h.water i) (h.wet i)) (h.rise i)) (h.cp i).le

omit [Fintype ι] in
/-- Radiation and conduction alone keep the divisor of each tile above zero. -/
theorem le_loss (h : b.Regular) (i : ι) : (b.emit + b.conduct i) / b.cp i ≤ b.loss i := by
  have h₁ := mul_nonneg (h.latent i) (dry_nonneg h i)
  have := h.heat i
  rw [loss]; linarith

omit [Fintype ι] in
theorem loss_pos (h : b.Regular) (i : ι) : 0 < b.loss i :=
  (div_pos (add_pos_of_pos_of_nonneg h.emit (h.conduct i)) (h.cp i)).trans_le (le_loss h i)

/-- **The determinant is at least 1.** -/
theorem one_le_det (h : b.Regular) : 1 ≤ b.det := by
  have hk := dry_nonneg h
  have hl := loss_pos h
  have hg (i : ι) : 0 ≤ b.water i * b.air i := mul_nonneg (h.water i) (h.air i)
  have hw (i : ι) : 0 ≤ (b.emit + b.conduct i) / b.cp i :=
    (div_pos (add_pos_of_pos_of_nonneg h.emit (h.conduct i)) (h.cp i)).le
  have hwk (i j : ι) (hi : b.share i ≠ 0) (hj : b.share j ≠ 0) :
      (b.latent i - b.latent j) * b.dry j ≤ (b.emit + b.conduct j) / b.cp j := by
    rw [dry, mul_div_assoc']
    exact div_le_div_of_nonneg_right (h.close i j hi hj) (h.cp j).le
  -- The four coefficients without the signs, as fractions over `loss`.
  have eA (i : ι) : b.heat i - b.heat i * (b.heat i / b.loss i) =
      b.heat i * ((b.emit + b.conduct i) / b.cp i + b.latent i * b.dry i) / b.loss i := by
    have := (hl i).ne'
    field_simp; rw [loss]; ring
  have eD (i : ι) : b.water i * b.air i - b.dry i * (b.latent i * (b.water i * b.air i) / b.loss i) =
      b.water i * b.air i * ((b.emit + b.conduct i) / b.cp i + b.heat i) / b.loss i := by
    have := (hl i).ne'
    field_simp; rw [loss]; ring
  have hS : 0 ≤ b.heatS := sum_nonneg fun i _ => mul_nonneg (h.share i) <| by
    rw [eA]; exact div_nonneg (mul_nonneg (h.heat i) (add_nonneg (hw i) (mul_nonneg (h.latent i) (hk i)))) (hl i).le
  have hQ : 0 ≤ b.waterQ := sum_nonneg fun i _ => mul_nonneg (h.share i) <| by
    rw [eD]; exact div_nonneg (mul_nonneg (hg i) (add_nonneg (hw i) (h.heat i))) (hl i).le
  have key : b.heatQ * b.waterS ≤ b.heatS * b.waterQ := by
    rw [← sub_nonneg, heatQ, waterS, heatS, waterQ, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    set f : ι → ι → K := fun i j =>
      b.share i * (b.heat i - b.heat i * (b.heat i / b.loss i))
          * (b.share j * (b.water j * b.air j - b.dry j * (b.latent j * (b.water j * b.air j) / b.loss j)))
        - b.share i * -(b.heat i * (b.latent i * (b.water i * b.air i) / b.loss i))
          * (b.share j * -(b.dry j * (b.heat j / b.loss j))) with hf
    have hs : 0 ≤ ∑ i, ∑ j, (f i j + f j i) := by
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      have e : f i j + f j i = b.share i * b.share j / (b.loss i * b.loss j) *
          (b.heat i * (b.water j * b.air j) * ((b.emit + b.conduct i) / b.cp i + b.latent i * b.dry i)
              * ((b.emit + b.conduct j) / b.cp j)
            + b.heat j * (b.water i * b.air i) * ((b.emit + b.conduct j) / b.cp j + b.latent j * b.dry j)
              * ((b.emit + b.conduct i) / b.cp i)
            + b.heat i * b.heat j * ((b.water j * b.air j)
                * ((b.emit + b.conduct i) / b.cp i - (b.latent j - b.latent i) * b.dry i)
              + (b.water i * b.air i) * ((b.emit + b.conduct j) / b.cp j - (b.latent i - b.latent j) * b.dry j))) := by
        have h₁ := (hl i).ne'
        have h₂ := (hl j).ne'
        rw [hf]
        simp only [eA, eD]
        generalize b.loss i = li at *
        generalize b.loss j = lj at *
        field_simp
        ring
      rw [e]
      rcases eq_or_ne (b.share i) 0 with hi | hi
      · simp [hi]
      rcases eq_or_ne (b.share j) 0 with hj | hj
      · simp [hj]
      have n₁ := mul_nonneg (h.latent i) (hk i)
      have n₂ := mul_nonneg (h.latent j) (hk j)
      have n₃ := sub_nonneg.2 (hwk j i hj hi)
      have n₄ := sub_nonneg.2 (hwk i j hi hj)
      have := h.heat i; have := h.heat j; have := hg i; have := hg j; have := hw i; have := hw j
      have := h.share i; have := h.share j; have := hl i; have := hl j
      positivity
    have : ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i)]
      ring
    linarith
  have hp := neg_nonneg.2 h.slopeS
  have hq := neg_nonneg.2 h.slopeQ
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hp hq)
  have := mul_nonneg hp hS
  have := mul_nonneg hq hQ
  rw [det]
  nlinarith

end Order

end SurfaceBalance

end Bjerknes.Physics

module

public import Bjerknes.Physics.ConvectionColumn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The energy of a column that convection changes

`CUDTDQN` (`arpifs/phys_ec/cudtdqn.F90`, CY48R1.1) turns the fluxes of the draughts into the equations of
`ConvectionColumn`, one for the humidity (`Draughts.vapour`) and one for the temperature (`Draughts.heat`). Layers and
levels are numbered as there, and the defaults are the same.

The draughts condense water and give its latent heat to the air. What matters is the sum of `cp * T` and `Lv * q`.
* `column_enthalpy`: **how much this sum changes in the column.** What remains is the latent heat of freezing: of the
  ice and snow that the draughts hand over, of what freezes and melts, and of the part of the condensate that the
  program treats as ice.
* `column_enthalpy_liquid`: **without ice, and with `Lv` as the latent heat in every layer, the column keeps this sum
  exactly.** The heating is the latent heat of the vapour that is lost.

With ice, the heat of freezing belongs to the ice that the cloud receives and to the snow that falls. Whether the
amounts that the program takes for them fit together depends on how it computes the draughts, which is not treated.
The program has a correction for this, which is off by default (`LMFENTHCONS`).
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K]

/-- What `CUDTDQN` reads. Amounts per area and time, at a level or in a layer. -/
structure Draughts (K : Type*) where
  /-- Mass of a layer per area, `(PAPH(JK+1) - PAPH(JK)) / RG`. -/
  mass : ℕ → K
  /-- Temperature in a layer and at a level, `PTEN` and `PTENH`. -/
  (T Th : ℕ → K)
  /-- Humidity in a layer and at a level, `PQEN` and `PQENH`. -/
  (q qh : ℕ → K)
  /-- Geopotential at a level, `PGEOH`. -/
  geo : ℕ → K
  /-- Net upward mass flux at a level, `PMFU + PMFD`. Above the downdraught, `PMFD` is zero. -/
  flux : ℕ → K
  /-- Upward flux of dry static energy and of vapour in the draughts, `PMFUS + PMFDS` and `PMFUQ + PMFDQ`. -/
  (dry moist : ℕ → K)
  /-- Upward flux of cloud water, `PMFUL`. -/
  water : ℕ → K
  /-- Increase of the precipitation from the top of a layer to its base, `PDMFUP`: what forms, less what evaporates and
  what is handed over. -/
  formed : ℕ → K
  /-- Cloud water handed over, `PLUDE`, and the liquid and the ice in it, `PLUDELI`. -/
  (given givenLiquid givenIce : ℕ → K)
  /-- Rain and snow handed over, `PSNDE`. -/
  (rain snow : ℕ → K)
  /-- What freezes in the updraught and what melts, `PLGLAC` and `PDPMEL`. -/
  (freezing melting : ℕ → K)
  /-- Latent heat of condensation in a layer, `ZALV`. -/
  latent : ℕ → K

namespace Draughts

variable (d : Draughts K) (cp Lv Ls Lf : K)

/-- The equation for the humidity. -/
def vapour : ConvectionColumn K where
  mass := d.mass
  flux := d.flux
  carried k := d.moist k - d.flux k * (d.qh k - d.q (k - 1)) + d.water k
  loss k := d.given k + d.formed k + d.rain k + d.snow k
  old := d.q

/-- The heat that a layer receives per area and time, without what crosses its boundaries. -/
def heating (k : ℕ) : K :=
  Lf * (d.freezing k - d.melting k) - d.latent k * (d.water (k + 1) - d.water k) + d.latent k * d.formed k
    + Lv * (d.givenLiquid k + d.rain k) + Ls * (d.givenIce k + d.snow k)

/-- The equation for the temperature. -/
def heat : ConvectionColumn K where
  mass := d.mass
  flux := d.flux
  carried k := (d.dry k - d.flux k * (cp * (d.Th k - d.T (k - 1)) + d.geo k)) / cp
  loss k := -d.heating Lv Ls Lf k / cp
  old := d.T

variable {d cp Lv Ls Lf} {dt : K} {n : ℕ}

/-- **The change of `cp * T + Lv * q` in the column is the latent heat of freezing in what the draughts hand over,
freeze and melt**, and in the part of the condensate that the program treats as ice. In the program `Lf = Ls - Lv`. The
boundary conditions are those of `column_new`. -/
theorem column_enthalpy (hcp : cp ≠ 0) (hm : ∀ k < n, d.mass k ≠ 0)
    (hd : ∀ k < n, d.vapour.diag dt k ≠ 0) (htop : d.flux 0 = 0 ∧ d.dry 0 = 0 ∧ d.moist 0 = 0 ∧ d.water 0 = 0)
    (hground : d.flux n = 0 ∧ d.dry n = 0 ∧ d.moist n = 0 ∧ d.water n = 0)
    (hgiven : ∀ k < n, d.given k = d.givenLiquid k + d.givenIce k) :
    ∑ k ∈ range n, d.mass k * (cp * ((d.heat cp Lv Ls Lf).new dt k - d.T k) + Lv * (d.vapour.new dt k - d.q k)) =
      dt * ∑ k ∈ range n, ((Ls - Lv) * (d.givenIce k + d.snow k) + Lf * (d.freezing k - d.melting k)
        + (d.latent k - Lv) * (d.formed k - (d.water (k + 1) - d.water k))) := by
  have hq := ConvectionColumn.column_new (c := d.vapour) hm hd (by simp [vapour, htop]) (by simp [vapour, hground])
    hground.1
  have hT := ConvectionColumn.column_new (c := d.heat cp Lv Ls Lf) hm hd (by simp [heat, htop])
    (by simp [heat, hground]) hground.1
  have hw : ∑ k ∈ range n, (d.water (k + 1) - d.water k) = 0 := by
    rw [sum_range_sub, hground.2.2.2, htop.2.2.2, sub_zero]
  let h := d.heat cp Lv Ls Lf
  calc _ = cp * ∑ k ∈ range n, h.mass k * (h.new dt k - h.old k)
        + Lv * ∑ k ∈ range n, d.vapour.mass k * (d.vapour.new dt k - d.vapour.old k)
        + dt * Lv * ∑ k ∈ range n, (d.water (k + 1) - d.water k) := by
          rw [hw, mul_zero, add_zero, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by simp only [h, heat, vapour]; ring
    _ = _ := by
      rw [hT, hq]
      simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      simp only [heat, vapour, heating, hgiven k (mem_range.1 hk)]
      field_simp
      ring

/-- **Without ice, and with `Lv` as the latent heat in every layer, the column keeps `cp * T + Lv * q` exactly.** -/
theorem column_enthalpy_liquid (hcp : cp ≠ 0) (hm : ∀ k < n, d.mass k ≠ 0)
    (hd : ∀ k < n, d.vapour.diag dt k ≠ 0) (htop : d.flux 0 = 0 ∧ d.dry 0 = 0 ∧ d.moist 0 = 0 ∧ d.water 0 = 0)
    (hground : d.flux n = 0 ∧ d.dry n = 0 ∧ d.moist n = 0 ∧ d.water n = 0)
    (hgiven : ∀ k < n, d.given k = d.givenLiquid k + d.givenIce k) (hlatent : ∀ k < n, d.latent k = Lv)
    (hice : ∀ k < n, d.givenIce k = 0 ∧ d.snow k = 0 ∧ d.freezing k = 0 ∧ d.melting k = 0) :
    ∑ k ∈ range n, d.mass k * (cp * ((d.heat cp Lv Ls Lf).new dt k - d.T k) + Lv * (d.vapour.new dt k - d.q k))
      = 0 := by
  rw [column_enthalpy hcp hm hd htop hground hgiven, sum_eq_zero, mul_zero]
  intro k hk
  have hk := mem_range.1 hk
  simp [hlatent k hk, hice k hk]

end Draughts

end Bjerknes.Physics

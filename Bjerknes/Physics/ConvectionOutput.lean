module

public import Bjerknes.Physics.ConvectionTendency
public import Bjerknes.Physics.ConvectiveMomentum
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# What the convection scheme returns to the rest of the model

`CUCALLN` (`arpifs/phys_ec/cucalln.F90`, CY48R1.1) calls the main routine of the convection scheme and computes fluxes
from the rates of change that it gets. By default, as far as we have found, the model only writes these fluxes out,
for budgets, and the forecast does not use them. Layer `k` lies between the levels `k` and `k + 1`, and fluxes are
positive downward.

* `fluxFrom`: the flux that gives the rates of change in the layers above a level, and is zero at the top.
  `stress_ground`: **convection puts no stress on the ground.**
* `vapourFlux`: the flux of vapour. The program subtracts the precipitation and the cloud water that the draughts hand
  over. `vapourFlux_ground`: **at the ground it is not zero, but the rain and snow that the draughts hand over to the
  cloud scheme**, because the program does not subtract them. They exist by default (`LMFDSNOW`), and no vapour
  crosses the ground in convection. Where the correction against negative humidity acts (`DetrainmentCorrection`), the
  water that it loses comes on top.
* `energyFlux`: the same for dry static energy. `energyFlux_add`: with the latent heat of the vapour it gives the
  change of `cp * T + Lv * q` in the layers above and the heat of freezing in the snow and ice. `energyFlux_ground`:
  **without ice the two fluxes at the ground add up to the heat from friction** (`frictionHeat`) with a minus sign,
  where `PLUDE` is the sum of liquid and ice. So the flux of dry static energy is not zero there either.

The statements at the ground need the same mass of the layers in the fluxes as in the scheme. The program takes the
pressure of the ground before the step for the fluxes and the one after it for the scheme, so in the model they hold
up to this difference.

`CUCCDIA` (`cuccdia.F90`) keeps the precipitation and the extent of the convective cloud. They are meant for the
radiation, but we have found no computation that uses them by default.

* `radiationRain`: the convective precipitation, or the vapour that condenses in the updraught if this is more.
* `mergedTop_foldl`, `foldl_max`: if radiation is not computed in every step, **the routine keeps the highest top and
  the lowest base of all steps** since the values were last set to 1. We have found no place that does this after the
  first step, and none that sets the precipitation back to zero.

The arithmetic is exact. Before the call `CUCALLN` raises the humidity to at least 1e-8. The rates of change count
from there, so this water is in no flux.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K]

/-- `PSTRCU` and `PSTRCV`: the flux at level `k` that gives the rates of change `x`. `m` is the mass of a layer per
area. -/
def fluxFrom (m x : ℕ → K) (k : ℕ) : K := -∑ j ∈ range k, m j * x j

/-- `PDIFCQ`: `x` is the rate of change of the humidity, `P` the flux of rain and snow and `w` the cloud water handed
over in a layer, liquid and ice. -/
def vapourFlux (m x P w : ℕ → K) (k : ℕ) : K := fluxFrom m x k - P k - ∑ j ∈ range k, w j

/-- `PDIFCS`: `x` is the rate of change of the temperature, `Pl` and `Ps` are the fluxes of rain and snow, `l` and `i`
the liquid and the ice handed over. By default the heat capacity does not depend on the humidity (`RVTMP2`). -/
def energyFlux (cp Lv Ls : K) (m x Pl Ps l i : ℕ → K) (k : ℕ) : K :=
  fluxFrom m (fun j => cp * x j) k + Lv * (Pl k + ∑ j ∈ range k, l j) + Ls * (Ps k + ∑ j ∈ range k, i j)

/-- The flux at the next level, as the program computes it. -/
theorem fluxFrom_succ (m x : ℕ → K) (k : ℕ) : fluxFrom m x (k + 1) = fluxFrom m x k - m k * x k := by
  rw [fluxFrom, fluxFrom, sum_range_succ]; ring

theorem fluxFrom_div {m a : ℕ → K} {dt : K} (k : ℕ) :
    fluxFrom m (fun j => a j / dt) k = -((∑ j ∈ range k, m j * a j) / dt) := by
  rw [fluxFrom, sum_div]
  exact congrArg _ (sum_congr rfl fun j _ => by ring)

/-- **The dry static energy and the latent heat of the vapour together.** -/
theorem energyFlux_add (cp Lv Ls : K) (m x y Pl Ps l i : ℕ → K) (k : ℕ) :
    energyFlux cp Lv Ls m x Pl Ps l i k + Lv * vapourFlux m y (fun j => Pl j + Ps j) (fun j => l j + i j) k =
      fluxFrom m (fun j => cp * x j + Lv * y j) k + (Ls - Lv) * (Ps k + ∑ j ∈ range k, i j) := by
  have h : fluxFrom m (fun j => cp * x j + Lv * y j) k = fluxFrom m (fun j => cp * x j) k + Lv * fluxFrom m y k := by
    simp only [fluxFrom, mul_neg, mul_sum, ← neg_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  rw [h, energyFlux, vapourFlux, sum_add_distrib]
  ring

section Ground

variable {d : Draughts K} {cp Lv Ls Lf dt : K} {n : ℕ} {Pl Ps : ℕ → K}

/-- **At the ground the flux of vapour is the rain and snow that the cloud scheme gets**, and the part of `PLUDE` that
is neither liquid nor ice. The conditions are those of `ConvectionColumn.column_precip`, and `formed` is how much the
flux of rain and snow grows in a layer. -/
theorem vapourFlux_ground (hdt : dt ≠ 0) (hm : ∀ k < n, d.mass k ≠ 0) (hd : ∀ k < n, d.vapour.diag dt k ≠ 0)
    (htop : d.flux 0 = 0 ∧ d.moist 0 = 0 ∧ d.water 0 = 0) (hground : d.flux n = 0 ∧ d.moist n = 0 ∧ d.water n = 0)
    (hP : Pl 0 + Ps 0 = 0)
    (hformed : ∀ k < n, d.formed k = Pl (k + 1) + Ps (k + 1) - (Pl k + Ps k)) :
    vapourFlux d.mass (fun k => (d.vapour.new dt k - d.q k) / dt) (fun k => Pl k + Ps k)
      (fun k => d.givenLiquid k + d.givenIce k) n =
        ∑ k ∈ range n, (d.rain k + d.snow k + (d.given k - (d.givenLiquid k + d.givenIce k))) := by
  have h := ConvectionColumn.column_precip (c := d.vapour) (given := fun k => d.given k + d.rain k + d.snow k)
    (rain := fun k => Pl k + Ps k) hm hd (by simp [Draughts.vapour, htop]) (by simp [Draughts.vapour, hground])
    hground.1 hP fun k hk => by simp only [Draughts.vapour, hformed k hk]; ring
  have h' : ∑ k ∈ range n, d.mass k * (d.vapour.new dt k - d.q k) = _ := h
  rw [vapourFlux, fluxFrom_div, h']
  simp only [sum_add_distrib, sum_sub_distrib]
  field_simp
  ring

/-- **Without ice the fluxes of dry static energy and of latent heat at the ground add up to the heat from friction with
a minus sign.** `h` is the rate of change of the temperature that `CUMASTRN` adds for it (`frictionHeat`). -/
theorem energyFlux_ground (hcp : cp ≠ 0) (hm : ∀ k < n, d.mass k ≠ 0) (hd : ∀ k < n, d.vapour.diag dt k ≠ 0)
    (htop : d.flux 0 = 0 ∧ d.dry 0 = 0 ∧ d.moist 0 = 0 ∧ d.water 0 = 0)
    (hground : d.flux n = 0 ∧ d.dry n = 0 ∧ d.moist n = 0 ∧ d.water n = 0)
    (hgiven : ∀ k < n, d.given k = d.givenLiquid k + d.givenIce k) (hlatent : ∀ k < n, d.latent k = Lv)
    (hice : ∀ k < n, d.givenIce k = 0 ∧ d.snow k = 0 ∧ d.freezing k = 0 ∧ d.melting k = 0) (hPs : Ps n = 0)
    (h : ℕ → K) :
    energyFlux cp Lv Ls d.mass (fun k => ((d.heat cp Lv Ls Lf).new dt k - d.T k) / dt + h k) Pl Ps d.givenLiquid
        d.givenIce n + Lv * vapourFlux d.mass (fun k => (d.vapour.new dt k - d.q k) / dt) (fun k => Pl k + Ps k)
        (fun k => d.givenLiquid k + d.givenIce k) n = -∑ k ∈ range n, d.mass k * (cp * h k) := by
  have h₁ := Draughts.column_enthalpy_liquid (Ls := Ls) (Lf := Lf) hcp hm hd htop hground hgiven hlatent hice
  have h₂ : ∑ j ∈ range n, d.mass j * (cp * (((d.heat cp Lv Ls Lf).new dt j - d.T j) / dt + h j)
      + Lv * ((d.vapour.new dt j - d.q j) / dt)) =
      (∑ j ∈ range n, d.mass j * (cp * ((d.heat cp Lv Ls Lf).new dt j - d.T j)
        + Lv * (d.vapour.new dt j - d.q j))) / dt + ∑ j ∈ range n, d.mass j * (cp * h j) := by
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [energyFlux_add, fluxFrom, h₂, h₁, hPs, sum_eq_zero fun k hk => (hice k (mem_range.1 hk)).1]
  simp

end Ground

/-- **Convection puts no stress on the ground**, if the draughts carry nothing through the top and the ground. -/
theorem stress_ground {w : DraughtWind K} {dt : K} {n : ℕ} (hm : ∀ k < n, w.mass k ≠ 0)
    (hd : ∀ k < n, w.column.diag dt k ≠ 0) (hu : w.up 0 = 0) (hw : w.down 0 = 0) (hun : w.up n = 0)
    (hwn : w.down n = 0) : fluxFrom w.mass (fun k => (w.new dt k - w.old k) / dt) n = 0 := by
  rw [fluxFrom_div, DraughtWind.momentum_column hm hd hu hw hun hwn, zero_div, neg_zero]

/-- What `CUCCDIA` stores in `PARPRC` if radiation is computed in every step. Else it adds this to what is there,
divided by the number of steps between two computations. `M`, `q` and `l` are the mass flux, the
humidity and the cloud water of the updraught at the cloud base, `q'` is the humidity at the top and `P` the
precipitation at the ground. -/
def radiationRain [LinearOrder K] (M q l q' P : K) : K := max (M * max (q + l - q') (q * 0.05)) P

/-- `KTOPC` after a step in which the cloud has its top at level `k`. It is 1 where there was no cloud yet. -/
def mergedTop (c k : ℕ) : ℕ := if min c k = 1 then k else min c k

/-- **After several steps `KTOPC` is the highest top of all of them.** -/
theorem mergedTop_foldl {a : ℕ} {l : List ℕ} (ha : 1 < a) (hl : ∀ k ∈ l, 1 < k) :
    (a :: l).foldl mergedTop 1 = l.foldl min a := by
  have h1 : mergedTop 1 a = a := by rw [mergedTop, min_eq_left ha.le, ite_eq_left rfl]
  rw [List.foldl_cons, h1]
  induction l generalizing a with
  | nil => rfl
  | cons k l ih =>
    have hk := hl k List.mem_cons_self
    have hmin : 1 < min a k := lt_min ha hk
    rw [List.foldl_cons, List.foldl_cons, mergedTop, ite_eq_right hmin.ne']
    refine ih hmin (fun j hj => hl j (List.mem_cons_of_mem k hj)) ?_
    rw [mergedTop, min_eq_left hmin.le, ite_eq_left rfl]

/-- **And `KBASEC` is the lowest base.** -/
theorem foldl_max {a : ℕ} {l : List ℕ} (ha : 1 ≤ a) : (a :: l).foldl max 1 = l.foldl max a := by
  rw [List.foldl_cons, max_eq_right ha]

end Bjerknes.Physics

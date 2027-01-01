module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ascent of the updraught

`CUASCN` (`arpifs/phys_ec/cuascn.F90`, CY48R1.1) follows the updraught of the convection scheme from level to level.
This file has its mass flux `m`, its buoyancy and its kinetic energy; `ConvectiveRain.lean` has the precipitation.
Humidity, dry static energy and cloud water after the mixing are `blended` of `Downdraught.lean`, and then vapour
condenses (`Layer.condense`). `h` is the relative humidity of the air around, at most 1.

* `leavingDeep`, with `CUENTR`, `enteringNext` and `enteringFirst`: how much air leaves and enters on the way to the
  next level. For shallow and mid-level convection twice as much enters (`ENTSHALP`), and `h` decides how much of it
  leaves.
* `shallow_flux`: **such an updraught grows only where the relative humidity is above 60 %**.
* `upward_eq`: **the mass flux at the upper level is the smaller of the limit and of what enters and leaves make of
  it**. So it does not exceed the limit, which is the mass of the layer above over a third of the time step.
* `entering_mem`: the limit takes away from the air that enters, but not more than there is.
* `kinetic_eq`: **the kinetic energy changes by the work of the buoyancy, less `2 δ` times the mean of old and new**.
  The `drag` `δ` grows with the air that enters, and is at most 1.
* `kinetic_mem`: without buoyancy it does not grow and does not become negative.
* `slowed_flux_le`: where the mean buoyancy of two levels is negative, the square root of the change in kinetic energy
  limits the mass flux. `le_slowed`: **if no kinetic energy is left, all the air leaves**.

`Continues` and `MidLevelStarts` say where the ascent goes on and where mid-level convection may begin (`CUBASMCN`).
Everything is in exact arithmetic, for the default settings and without stochastic perturbations.
-/

@[expose] public section

namespace Bjerknes.Physics

/-! ### Air that enters and leaves -/

section Mixing

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZDMFDE` for deep convection, before the limit. `c` is `DETRPEN` and `dz` the distance of the levels. -/
def leavingDeep (c dz h m : K) : K := min (c * (m * dz)) (3 / 4 * m) * (8 / 5 - h)

/-- `ZOENTR`: the air that enters on the way from a level in the cloud to the next. `c` is `ENTRORG`, `h` and `dz`
belong to the layer above, and `s` is the humidity at saturation over that at the cloud base, at most 1. This is for a
buoyancy above -0.2 K; else nothing enters. In deep and shallow convection nothing enters in the first step above the
cloud base either. -/
def enteringNext (c dz h s m : K) : K := min (2 / 5) (c * (13 / 10 - h) * dz * s ^ 3) * m

/-- `ZOENTR` in the first step of mid-level convection above its base. Here `h` and `dz` belong to the layer of the
base. -/
def enteringFirst (c dz h m : K) : K := min (2 / 5) (c * (1 - h) * dz) * m

variable [IsStrictOrderedRing K]

theorem enteringNext_mem {c dz h s m : K} (hc : 0 ≤ c) (hz : 0 ≤ dz) (hh : h ≤ 1) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    0 ≤ enteringNext c dz h s m ∧ enteringNext c dz h s m ≤ 2 / 5 * m := by
  have : 0 ≤ 13 / 10 - h := by linarith
  exact ⟨mul_nonneg (le_min (by norm_num) (by positivity)) hm, mul_le_mul_of_nonneg_right (min_le_left _ _) hm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For shallow and mid-level convection, before the limit: `e` enters and `e * (1.6 - h)` leaves. -/
theorem shallow_flux [CharZero K] (m e h : K) : m + e - e * (8 / 5 - h) = m + e * (h - 3 / 5) := by ring

end Mixing

/-! ### The limit for the mass flux -/

section MassFlux

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZCHANGE` at first: how much more than the limit `M` there would be. `m` is the mass flux at the lower level, `e`
enters and `d` leaves. -/
def tooMuch (M m e d : K) : K := max (m + e - d - M) 0

/-- `ZXE`: the part that the program takes away from the air that enters. The rest is what the lower level already had
too much. -/
def notEntering (M m e d : K) : K := max (tooMuch M m e d - max (m - M) 0) 0

/-- `ZDMFEN` after the limit. -/
def entering (M m e d : K) : K := e - notEntering M m e d

/-- `ZDMFDE` after the limit. -/
def leaving (M m e d : K) : K := d + (tooMuch M m e d - notEntering M m e d)

/-- `PMFU` at the upper level. -/
def upward (M m e d : K) : K := m + entering M m e d - leaving M m e d

variable [IsStrictOrderedRing K] {M m e d : K}

theorem upward_eq : upward M m e d = min (m + e - d) M := by
  have : upward M m e d = m + e - d - tooMuch M m e d := by
    unfold upward entering leaving
    ring
  rw [this, tooMuch]
  rcases le_total (m + e - d) M with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

theorem entering_mem (he : 0 ≤ e) (hd : 0 ≤ d) : 0 ≤ entering M m e d ∧ entering M m e d ≤ e := by
  refine ⟨?_, sub_le_self _ (le_max_right _ _)⟩
  have h1 := le_max_left (m - M) 0
  have h2 := le_max_right (m - M) 0
  exact sub_nonneg.2 (max_le (sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))) he)

/-- The limit only lets more air leave. -/
theorem le_leaving : d ≤ leaving M m e d := by
  have h0 := le_max_right (m + e - d - M) 0
  have h1 := le_max_right (m - M) 0
  have : notEntering M m e d ≤ tooMuch M m e d := max_le (by linarith) h0
  unfold leaving
  linarith

end MassFlux

/-! ### Buoyancy and kinetic energy -/

section Motion

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZBUO`: the difference in virtual temperature to the air around, `Te` and `qe`. The cloud water `l` and the
precipitation `r` of the level below make the draught heavier. `R` is `RETV`. -/
def updraughtBuoyancy (R T q l r Te qe : K) : K := T * (1 + R * q - l - r) - Te * (1 + R * qe)

/-- `ZDKEN`, with `Z_CWDRAG`. `x` is the air that enters, or if none does the air that leaves, and `m` the mass flux at
the lower level. The program divides by at least `RMFCMIN`. -/
def drag (x m : K) : K := min 1 ((1 + 3 / 8 * 0.506 / 0.2) * x / m)

/-- `ZDKBUO`: a third of the work of the buoyancy. `dφ` is the difference of the geopotential, and `b` and `b'` are the
buoyancy at the upper and the lower level. `Tv` is the virtual temperature of the air around. -/
def buoyancyWork (dφ b b' Tv : K) : K := dφ * (1 / 3) * ((b + b') / 2 / Tv)

/-- `PKINEU` at the upper level, from `k` at the lower level. `δ` is the drag and `w` the work. -/
def kinetic (k δ w : K) : K := max (-1000) ((k * (1 - δ) + w) / (1 + δ))

/-- Whether the ascent goes on above this level. `k` is the kinetic energy, `m` the mass flux, `b` the buoyancy, and `γ`
the change of the temperature around with height. -/
def Continues (k m b γ : K) : Prop := (0 < k ∧ 0 < m) ∧ (-2 < b ∨ γ < -3e-3)

/-- `CUBASMCN`: whether mid-level convection may begin in a layer below the level `NJKT7`, in a column without other
convection. It begins with the humidity and the dry static energy of the layer, and without cloud water. -/
def MidLevelStarts (q qs : K) : Prop := 0.8 * qs < q

/-- Its mass flux at first, from the rate `ω` at which the pressure changes along the flow. -/
def midLevelFlux (g ω : K) : K := min (max 1e-6 (-ω / g)) 2

variable [IsStrictOrderedRing K]

theorem kinetic_eq {k δ w : K} (hδ : 0 ≤ δ) (h : -1000 ≤ (k * (1 - δ) + w) / (1 + δ)) :
    kinetic k δ w - k = w - 2 * δ * ((k + kinetic k δ w) / 2) := by
  have : 1 + δ ≠ 0 := by positivity
  rw [kinetic, max_eq_right h]
  field_simp
  ring

theorem kinetic_mem {k δ : K} (hk : 0 ≤ k) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : 0 ≤ kinetic k δ 0 ∧ kinetic k δ 0 ≤ k := by
  have h : 0 ≤ (k * (1 - δ) + 0) / (1 + δ) := by
    have : 0 ≤ 1 - δ := sub_nonneg.2 h1
    positivity
  refine ⟨h.trans (le_max_right _ _), max_le (by linarith) ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Motion

/-- `ZDMFDE` where the mean buoyancy is negative: `d` is what leaves otherwise, and `k` and `k'` are the kinetic energy
at the upper and the lower level. -/
noncomputable def slowed (d m h k k' : ℝ) : ℝ :=
  max d (m * (1 - (8 / 5 - h) * √(max 0 (min 1 (k / max 1e-3 k')))))

theorem slowed_flux_le (d m e h k k' : ℝ) :
    m + e - slowed d m h k k' ≤ m * (8 / 5 - h) * √(max 0 (min 1 (k / max 1e-3 k'))) + e := by
  have := le_max_right d (m * (1 - (8 / 5 - h) * √(max 0 (min 1 (k / max 1e-3 k')))))
  unfold slowed
  linarith

theorem le_slowed {d m h k k' : ℝ} (hk : k ≤ 0) : m ≤ slowed d m h k k' := by
  have : k / max 1e-3 k' ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hk ((by norm_num : (0 : ℝ) ≤ 1e-3).trans (le_max_left _ _))
  rw [slowed, max_eq_left ((min_le_right _ _).trans this), Real.sqrt_zero]
  exact (by simp : m = m * (1 - (8 / 5 - h) * 0)).le.trans (le_max_right _ _)

end Bjerknes.Physics

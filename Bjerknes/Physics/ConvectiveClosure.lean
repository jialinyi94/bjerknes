module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How strong the convection is

`CUMASTRN` (`arpifs/phys_ec/cumastrn.F90`, CY48R1.1) lets the other routines compute the draughts with a guess of the
mass flux at the cloud base. Its section 6 then finds the mass flux that fits and multiplies the draughts by a number.

* **Deep convection.** The air that sinks around the cloud becomes warmer, and that uses up the CAPE. `warming` is the
  rate for the first guess. **With the mass flux `deepFlux` the CAPE is used up in the time scale** (`deep_closure`),
  as long as no limit acts. The CAPE here is `capeTaken`, after corrections for the air below the cloud and for the
  moisture that the wind brings. The time scale is `turnover`, kept between 12 minutes and 3 hours by `timeScale`:
  the time that the air needs to rise through the cloud, times a factor for the distance between the grid points
  (`gridFactor`). **The factor jumps from 1 to 1.1024 at a distance of 8 km** (`tendsto_gridFactor`,
  `gridFactor_8000`).
* **Shallow convection**, where the layer below the cloud receives energy. **With the mass flux `shallowFlux` the
  draughts carry as much moist static energy through the cloud base as this layer receives**, if `h` is the excess of
  energy in them there (`shallow_closure`). The program takes for `h` a mean over two levels, which is at least
  `0.1 * RCPD`, and where the mass flux would be large and `h` is small it takes `0.75 * RCPD`. So there the balance is
  not exact.
* **Limits.** The mass flux of the updraught must not exceed a limit at any level, and one factor for the whole
  updraught sees to it (`finalScale_le`). It is the largest that does so, unless it is the factor from before
  (`finalScale_eq_or`). In deep and shallow convection the program multiplies the downdraught by the number from before
  these limits. So the ratio of the two draughts changes if a limit acts above the cloud base. In mid-level convection
  the downdraught stays as it was.

The constants and the formulas for the time scale are empirical; nothing is said about how good they are. The
arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

section Closure

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZHEAT`. `a k` is the change of the virtual potential temperature between the layers at level `k`, over the
temperature, and `M k` the mass flux of both draughts. Levels where the air would cool do not count. -/
def warming (g : K) (a M : ℕ → K) (top base : ℕ) : K := ∑ k ∈ Ioc top base, max 0 (a k * (g * M k))

/-- The CAPE that the convection uses up: `C` is the CAPE and `x` what is left after the corrections. The program sums the
buoyancy over the pressure, so the unit is Pa. -/
def capeTaken (C x : K) : K := min (max (0.05 * C) x) 5000

/-- `ZXTAU`, in s, for the time `τ` before the limits. -/
def timeScale (τ : K) : K := max 720 (min 10800 τ)

/-- `ZMFUB1` of deep convection before the limit for the layer. `M` is the first guess and `H` the warming that goes
with it. -/
def deepFlux (C M H τ : K) : K := max (C * M / (max 1e-4 H * τ)) 0.001

/-- `ZMFUB1` of shallow convection before the limit for the layer. `D` is the rate of change of moist static energy
below the cloud, summed over the pressure, and `h` the excess of this energy in the draughts. -/
def shallowFlux (g D h : K) : K := D / (g * h)

/-- The mass flux below the cloud base, `p` and `pb` being the pressures there and at the cloud base. -/
def belowBase (M ps p pb : K) : K := M * ((ps - p) / (ps - pb))

/-- `ZMFS` after one level with the limit `l` and the mass flux `M`. -/
def limited (s l M : K) : K := if l < M * s then max (min s (l / M)) 1e-10 else s

/-- `ZMFS` after the levels `k < n`. -/
def finalScale (s : K) (l M : ℕ → K) : ℕ → K
  | 0 => s
  | n + 1 => limited (finalScale s l M n) (l n) (M n)

omit [LinearOrder K] in
/-- **The draughts carry as much moist static energy through the cloud base as the layer below receives.** `M` is the
mass flux of the updraught and `ε * M` that of the downdraught; `u`, `d` and `e` are the energies of the updraught, of
the downdraught and of the air around, which fills the gap. -/
theorem shallow_closure {g D ε u d e M : K} (hg : g ≠ 0) (hh : u - ε * d - (1 - ε) * e ≠ 0)
    (hM : M = shallowFlux g D (u - ε * d - (1 - ε) * e)) : g * (M * u - ε * M * d - (M - ε * M) * e) = D := by
  have h : g * (M * u - ε * M * d - (M - ε * M) * e) = M * (g * (u - ε * d - (1 - ε) * e)) := by ring
  rw [h, hM, shallowFlux, div_mul_cancel₀ _ (mul_ne_zero hg hh)]

theorem limited_le {s l M : K} (hs : 1e-10 ≤ s) : limited s l M ≤ s := by
  rw [limited]
  split_ifs
  · exact max_le (min_le_left _ _) hs
  · exact le_rfl

theorem le_limited {s l M : K} (hs : 1e-10 ≤ s) : 1e-10 ≤ limited s l M := by
  rw [limited]
  split_ifs
  · exact le_max_right _ _
  · exact hs

theorem le_finalScale {s : K} (hs : 1e-10 ≤ s) (l M : ℕ → K) (n : ℕ) : 1e-10 ≤ finalScale s l M n := by
  induction n with
  | zero => exact hs
  | succ n ih => exact le_limited ih

theorem finalScale_anti {s : K} (hs : 1e-10 ≤ s) (l M : ℕ → K) : Antitone (finalScale s l M) :=
  antitone_nat_of_succ_le fun n => limited_le (le_finalScale hs l M n)

variable [IsStrictOrderedRing K]

theorem warming_smul {g s : K} (hs : 0 ≤ s) (a M : ℕ → K) (top base : ℕ) :
    warming g a (fun k => s * M k) top base = s * warming g a M top base := by
  rw [warming, warming, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_max_of_nonneg _ _ hs, mul_zero]
  congr 1
  ring

/-- **With the new mass flux the warming uses up the CAPE in the time `τ`**, if no limit acts. `F` is the mass flux of
both draughts that goes with the first guess `M`. -/
theorem deep_closure {g C M τ : K} {a F : ℕ → K} {top base : ℕ} (hM : 0 < M) (hτ : 0 < τ)
    (hH : 1e-4 ≤ warming g a F top base) (h : 0.001 ≤ C * M / (warming g a F top base * τ)) :
    warming g a (fun k => deepFlux C M (warming g a F top base) τ / M * F k) top base * τ = C := by
  have h0 : 0 < warming g a F top base := lt_of_lt_of_le (by norm_num) hH
  have h1 : 0 < C * M / (warming g a F top base * τ) := lt_of_lt_of_le (by norm_num) h
  rw [deepFlux, max_eq_right hH, max_eq_left h, warming_smul (div_pos h1 hM).le]
  field_simp

/-- **The updraught stays within the limit at each level**, unless that would need a factor below `1e-10`. -/
theorem finalScale_le {s : K} {l M : ℕ → K} {n k : ℕ} (hs : 1e-10 ≤ s) (hk : k < n) (hM : 0 ≤ M k)
    (hl : M k * 1e-10 ≤ l k) : M k * finalScale s l M n ≤ l k := by
  refine (mul_le_mul_of_nonneg_left (finalScale_anti hs l M (Nat.succ_le_of_lt hk)) hM).trans ?_
  rw [finalScale, limited]
  split_ifs with h
  · rcases hM.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hl ⊢; exact hl
    · rw [mul_max_of_nonneg _ _ hM]
      refine max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans ?_) hl
      rw [mul_div_cancel₀ _ h0.ne']
  · exact not_lt.1 h

/-- **The factor is not smaller than it must be**: it is the one from before, or the updraught reaches the limit at
some level. -/
theorem finalScale_eq_or {s : K} {l M : ℕ → K} (hs : 1e-10 ≤ s) (n : ℕ) (hM : ∀ k < n, 0 ≤ M k)
    (hl : ∀ k < n, M k * 1e-10 ≤ l k) :
    finalScale s l M n = s ∨ ∃ k < n, 0 < M k ∧ M k * finalScale s l M n = l k := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    have h1 := le_finalScale hs l M n
    rw [finalScale, limited]
    split_ifs with h
    · right
      have h0 : 0 < M n := by
        rcases (hM n n.lt_succ_self).eq_or_lt with h0 | h0
        · have := hl n n.lt_succ_self
          rw [← h0, zero_mul] at this h
          exact absurd h (not_lt.2 this)
        · exact h0
      refine ⟨n, n.lt_succ_self, h0, ?_⟩
      have h2 : l n / M n < finalScale s l M n := (div_lt_iff₀' h0).2 h
      rw [min_eq_right h2.le, max_eq_left ((le_div_iff₀' h0).2 (hl n n.lt_succ_self)), mul_div_cancel₀ _ h0.ne']
    · rcases ih (fun k hk => hM k (hk.trans n.lt_succ_self)) (fun k hk => hl k (hk.trans n.lt_succ_self)) with
        h2 | ⟨k, hk, h3, h2⟩
      · exact .inl h2
      · exact .inr ⟨k, hk.trans n.lt_succ_self, h3, h2⟩

end Closure

/-- `ZTAURES`: the factor for the distance `dx` between the grid points, in m. -/
noncomputable def gridFactor (dx : ℝ) : ℝ :=
  if dx < 8000 then 1 + Real.log (8000 / dx) ^ 2
  else if 125000 < dx then min 3 (1 + 1.6 * dx / 125000) else 1 + 1.6 * dx / 125000

/-- `ZTAU`, in s. `Φ` is the difference of the geopotential between the top and the base of the cloud, and `w` the
mean speed of the updraught. -/
noncomputable def turnover (g Φ w dx : ℝ) : ℝ := Φ / ((2 + min 15 w) * g) * gridFactor dx

theorem one_le_gridFactor {dx : ℝ} (h : 0 ≤ dx) : 1 ≤ gridFactor dx := by
  have h1 : (1 : ℝ) ≤ 1 + 1.6 * dx / 125000 := by linarith [show 0 ≤ 1.6 * dx / 125000 by positivity]
  rw [gridFactor]
  split_ifs
  · linarith [sq_nonneg (Real.log (8000 / dx))]
  · exact le_min (by norm_num) h1
  · exact h1

theorem gridFactor_8000 : gridFactor 8000 = 1.1024 := by
  norm_num [gridFactor]

/-- Just below 8 km the factor is close to 1. -/
theorem tendsto_gridFactor : Filter.Tendsto gridFactor (nhdsWithin 8000 (Set.Iio 8000)) (nhds 1) := by
  have h : ContinuousAt (fun dx : ℝ => 1 + Real.log (8000 / dx) ^ 2) 8000 := by
    refine continuousAt_const.add (ContinuousAt.pow (ContinuousAt.log ?_ (by norm_num)) 2)
    exact continuousAt_const.div continuousAt_id (by norm_num)
  have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 8000))
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx hdx
  rw [gridFactor, ite_eq_left (show dx < 8000 from hdx)]

end Bjerknes.Physics

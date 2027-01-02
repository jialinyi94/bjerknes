module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The final fluxes of the draughts

Sections 1 and 1.5 of `CUFLXN` (`arpifs/phys_ec/cuflxn.F90`, CY48R1.1) prepare the fluxes of the draughts for the
tendencies (`ConvectionTendency`). Level `k` is the upper boundary of layer `k`, `b` is the level of the cloud base,
and all fluxes are upward, so the mass flux of the downdraught is not positive.

* `excess`: what a draught carries more than the air around it would.
* `toGround`: below the cloud base, the fluxes of the updraught decrease with pressure to zero at the ground, linearly
  or, for mid-level convection, with the square. The program computes this in two steps, from `b` to `b + 1` and from
  there down; `toGround_mul` says that this is the same. `toGround_mem`, `toGround_ground`: the factor is between 0
  and 1, and 0 at the ground.
* `vapourAtBase`, `dryAtBase`: the program evaporates the cloud water at the base. `base_energy`: **this keeps the
  flux of water and the flux of moist static energy.**
* `downScale`: the program makes the whole downdraught weaker, if it is stronger than 98 % of the updraught at some
  level. `net_ge`: **after this, the net mass flux is nowhere downward by more than the tolerance `ε`** of 1e-15 kg
  per m² and s. `ConvectionColumn.new_nonneg` needs a net flux that is not downward at all. By `net_nonneg` this holds
  where the updraught is at least 5e-14 kg per m² and s; below that it can fail (`BjerknesTest`). Later `CUMASTRN` can
  change the mass flux at the top of the downdraught once more.
* `newStart`: this change. `newStart_le`: **it never makes the downdraught stronger**, if the mass flux at the next
  level is at most 1.3 times as large. That is so, because `CUDDRAFN` lets it grow by at most 30 % (`below_le`) and
  later steps multiply both by the same factor, or the lower one by a smaller factor. So `net_ge` still holds.

If the downdraught ends at level `b + 1`, its fluxes decrease to the ground in the same way, before the scaling.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K]

/-- `PMFUS`, `PMFUQ`, `PMFDS` and `PMFDQ` after section 1: `carried` is the flux in the draught, `m` its mass flux, and
`env` the value in the air around it. -/
def excess (carried m env : K) : K := carried - m * env

/-- `ZZP`: the factor from a level with pressure `p'` to one with pressure `p`, where `pg` is the pressure at the
ground. The exponent `e` is 2 for mid-level convection and 1 otherwise. -/
def toGround (e : ℕ) (pg p' p : K) : K := ((pg - p) / (pg - p')) ^ e

/-- The fluxes of vapour and of dry static energy at the cloud base that the levels below start from. `water` is the
flux of cloud water, and `L` its latent heat. -/
def vapourAtBase (moist water : K) : K := moist + water

@[inherit_doc vapourAtBase]
def dryAtBase (L dry water : K) : K := dry - L * water

variable {e : ℕ} {pg p p' p'' : K}

theorem toGround_mul (h : pg - p' ≠ 0) : toGround e pg p'' p' * toGround e pg p' p = toGround e pg p'' p := by
  rw [toGround, toGround, toGround, ← mul_pow, mul_comm, div_mul_div_cancel₀ h]

theorem toGround_ground (he : e ≠ 0) : toGround e pg p' pg = 0 := by
  rw [toGround, sub_self, zero_div, zero_pow he]

/-- **The flux of moist static energy stays the same at the cloud base.** That of water does so by definition. -/
theorem base_energy (L dry moist water : K) :
    dryAtBase L dry water + L * vapourAtBase moist water = dry + L * moist := by
  rw [dryAtBase, vapourAtBase]; ring

variable [LinearOrder K]

/-- `ZMFS` after the first `n` levels: the smallest factor that a level asks for. `up` and `down` are the mass fluxes,
and `c` is 0.98. -/
def downScale (c ε : K) (up down : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => if down n + |up n| * c + ε < 0 then min (downScale c ε up down n) (-(|up n| * c) / down n) else
      downScale c ε up down n

variable [IsStrictOrderedRing K]

theorem toGround_mem (h : p' ≤ p) (hp : p ≤ pg) (h' : p' < pg) : 0 ≤ toGround e pg p' p ∧ toGround e pg p' p ≤ 1 := by
  have h1 : 0 < pg - p' := sub_pos.2 h'
  have h2 : 0 ≤ (pg - p) / (pg - p') := div_nonneg (sub_nonneg.2 hp) h1.le
  exact ⟨pow_nonneg h2 _, pow_le_one₀ h2 ((div_le_one h1).2 (by linarith))⟩

variable {c ε : K} {up down : ℕ → K}

theorem downScale_mem (hc : 0 ≤ c) (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ downScale c ε up down n ∧ downScale c ε up down n ≤ 1 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [downScale]
    split_ifs
    · refine ⟨le_min ih.1 ?_, (min_le_left _ _).trans ih.2⟩
      have : 0 ≤ |up n| * c := by positivity
      exact div_nonneg_of_nonpos (neg_nonpos.2 this) (by linarith)
    · exact ih

omit [IsStrictOrderedRing K] in
theorem downScale_anti (c ε : K) (up down : ℕ → K) : Antitone (downScale c ε up down) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [downScale]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- **After the scaling the net mass flux is at least a part `1 - c` of the updraught, less `ε`.** -/
theorem net_ge (hc : 0 ≤ c) (hε : 0 ≤ ε) {k n : ℕ} (hu : 0 ≤ up k) (hk : k < n) :
    (1 - c) * up k - ε ≤ up k + downScale c ε up down n * down k := by
  have h := downScale_mem (up := up) (down := down) hc hε n
  have key : -(up k * c) - ε ≤ downScale c ε up down n * down k := by
    have h0 : 0 ≤ up k * c := by positivity
    by_cases hs : down k + |up k| * c + ε < 0
    · have hd' : down k < 0 := by rw [abs_of_nonneg hu] at hs; linarith
      have : downScale c ε up down n ≤ -(|up k| * c) / down k := by
        refine (downScale_anti c ε up down (Nat.succ_le_of_lt hk)).trans ?_
        rw [downScale, ite_eq_left hs]
        exact min_le_right _ _
      have := mul_le_mul_of_nonpos_right this hd'.le
      rw [div_mul_cancel₀ _ hd'.ne, abs_of_nonneg hu] at this
      linarith
    · rw [abs_of_nonneg hu] at hs
      rcases le_total 0 (down k) with hd | hd
      · linarith [mul_nonneg h.1 hd]
      · linarith [mul_le_mul_of_nonpos_right h.2 hd]
  linarith

/-- **So it is not downward where the updraught is at least `ε / (1 - c)`**, which is 5e-14 kg per m² and s. -/
theorem net_nonneg (hc : 0 ≤ c) (hε : 0 ≤ ε) {k n : ℕ} (hu : 0 ≤ up k) (hk : k < n) (h : ε ≤ (1 - c) * up k) :
    0 ≤ up k + downScale c ε up down n * down k :=
  (sub_nonneg.2 h).trans (net_ge hc hε hu hk)

/-- `-PMFD` at the start of the downdraught after the change in `CUMASTRN`: `m` is the one before and `n` the one at the
next level, and `q` and `q'` are the downward fluxes of vapour there, without what the air around would carry. -/
def newStart (q q' m n : K) : K := if 0.3 * q' < q then 0.3 * n else m

/-- **The change never makes the downdraught stronger**, if it grows by at most 30 % to the next level. -/
theorem newStart_le {q q' m n : K} (hm : 0 ≤ m) (hn : n ≤ (1 + 0.3) * m) : newStart q q' m n ≤ m := by
  rw [newStart]
  split_ifs
  · linarith
  · exact le_rfl

end Bjerknes.Physics

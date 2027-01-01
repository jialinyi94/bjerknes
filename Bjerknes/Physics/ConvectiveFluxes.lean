module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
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
  level. `net_nonneg`: **after this, the net mass flux is nowhere downward**, apart from the tolerance `ε` of 1e-15 kg
  per m² and s. `ConvectionColumn.new_nonneg` needs this. Later `CUMASTRN` can change the mass flux at the top of the
  downdraught once more, which is not treated.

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

/-- **The flux of moist static energy, and that of water, stay the same at the cloud base.** -/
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

theorem downScale_mem (hc : 0 ≤ c) (hd : ∀ k, down k ≤ 0) (n : ℕ) :
    0 ≤ downScale c ε up down n ∧ downScale c ε up down n ≤ 1 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [downScale]
    split_ifs
    · refine ⟨le_min ih.1 ?_, (min_le_left _ _).trans ih.2⟩
      exact div_nonneg_of_nonpos (neg_nonpos.2 (by positivity)) (hd n)
    · exact ih

omit [IsStrictOrderedRing K] in
theorem downScale_anti (c ε : K) (up down : ℕ → K) : Antitone (downScale c ε up down) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [downScale]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- **After the scaling the net mass flux is at least a part `1 - c` of the updraught, less `ε`.** -/
theorem net_nonneg (hc : 0 ≤ c) (hε : 0 ≤ ε) (hu : ∀ k, 0 ≤ up k) (hd : ∀ k, down k ≤ 0) {k n : ℕ} (hk : k < n) :
    (1 - c) * up k - ε ≤ up k + downScale c ε up down n * down k := by
  have h := downScale_mem (ε := ε) (up := up) hc hd n
  have key : -(up k * c) - ε ≤ downScale c ε up down n * down k := by
    by_cases hs : down k + |up k| * c + ε < 0
    · have hd' : down k < 0 := by have := hu k; rw [abs_of_nonneg this] at hs; nlinarith [mul_nonneg this hc]
      have : downScale c ε up down n ≤ -(|up k| * c) / down k := by
        refine (downScale_anti c ε up down (Nat.succ_le_of_lt hk)).trans ?_
        rw [downScale, ite_eq_left hs]
        exact min_le_right _ _
      have := mul_le_mul_of_nonpos_right this hd'.le
      rw [div_mul_cancel₀ _ hd'.ne, abs_of_nonneg (hu k)] at this
      linarith
    · rw [abs_of_nonneg (hu k)] at hs
      nlinarith [hd k, mul_le_mul_of_nonpos_right h.2 (hd k)]
  linarith

end Bjerknes.Physics

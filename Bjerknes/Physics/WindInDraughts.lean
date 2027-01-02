module

public import Bjerknes.Physics.Downdraught
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The wind in the draughts of the convection scheme

After `CUFLXN`, `CUMASTRN` (`arpifs/phys_ec/cumastrn.F90`, CY48R1.1) computes the wind in the draughts, which `CUDUDV`
then uses to change the wind of the column (`ConvectiveMomentum`).

* **Mixing.** From level to level air enters and leaves. First the program corrects the air that leaves, and after
  that none enters at a negative rate (`entrainment_detrainment`). It leaves out the lowest layer, where the program
  later replaces the wind in the downdraught anyway. **So the wind in the draught lies between the wind in it before
  and the wind around it** (`draughtWind_mem`), if the mass flux is at least 1e-8 and no more air leaves than there
  was. The second condition is an assumption. Where a downdraught ends, the first fails, and the program gives the
  wind 0, which a mass flux of 0 multiplies.
* **Below the cloud base** the program chooses the wind in the updraught so that **its flux of momentum relative to
  the air around decreases linearly with pressure to zero at the ground** (`flux_windBelow`), before the next change.
  For mid-level convection the decrease is quadratic.
* **A change of the wind.** From each component of the wind in the updraught the program takes 0.3 m/s, or all of it
  if it is less (`abs_windSlowed`). By the comment in the code this corrects a bias of the wind. The change depends on
  the frame of reference: it would be another one if the same wind were added everywhere.
* **The limit.** For the momentum the program makes the mass fluxes of both draughts smaller by one factor. **Then the
  updraught empties no layer in one time step** (`momentumScale_le`). For heat and water the limit is three times as
  large (`ConvectiveClosure`).

The size of the change, 0.3 m/s, is empirical; nothing is said about how good it is. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZERATE`: the air that enters a draught between two levels, whose mass flux is `M` at the one it has come from and
`N` at the next, if `D` leaves it. For the downdraught the mass fluxes are `-PMFD`. -/
def entrainment (M N D : K) : K := N - M + D

/-- `PMFUDE_RATE` and `PMFDDE_RATE` after the correction of `CUMASTRN`. -/
def detrainment (M N D : K) : K := if entrainment M N D < 0 then D - entrainment M N D else D

/-- `ZUU` and `ZUD`: the wind in the draught at the next level, from the wind `a` in it before and the wind `b` around
it. -/
def draughtWind (M N D a b : K) : K := (a * M + entrainment M N D * b - D * a) / max 1e-8 N

/-- `ZUU` below the cloud base: `b` is the wind in the layer above, `F` the flux of momentum at the cloud base
relative to the wind in the layer above the base, and `z` what part of the pressure down to the ground is left. -/
def windBelow (M F z b : K) : K := b + F * z / max 1e-8 M

/-- The change of `ZUU` with `RUVPER`. -/
def windSlowed (x : K) : K := x - min |x| 0.3 * if 0 ≤ x then 1 else -1

/-- `ZMFS` for the momentum, after the levels `k < n`: `l k` is the mass flux that empties the layer above in one
step. -/
def momentumScale (l M : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => if l n < M n then min (momentumScale l M n) (l n / M n) else momentumScale l M n

variable [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **After the correction air does not enter at a negative rate.** -/
theorem entrainment_detrainment (M N D : K) : entrainment M N (detrainment M N D) = max 0 (entrainment M N D) := by
  rw [detrainment]
  split_ifs with h
  · rw [max_eq_left h.le, entrainment, entrainment]; ring
  · rw [max_eq_right (not_lt.1 h)]

theorem detrainment_le {M N D : K} (hN : 0 ≤ N) (hD : D ≤ M) : detrainment M N D ≤ M := by
  rw [detrainment]
  split_ifs with h
  · rw [entrainment]; linarith
  · exact hD

/-- **The wind in the draught lies between the wind in it before and the wind around it.** -/
theorem draughtWind_mem {M N D a b : K} (hN : 1e-8 ≤ N) (hD : D ≤ M) :
    min a b ≤ draughtWind M N (detrainment M N D) a b ∧ draughtWind M N (detrainment M N D) a b ≤ max a b := by
  have h0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have h : draughtWind M N (detrainment M N D) a b =
      blended M (entrainment M N (detrainment M N D)) (detrainment M N D) a b := by
    rw [draughtWind, blended, max_eq_right hN]
    congr 1 <;> rw [entrainment] <;> ring
  rw [h]
  refine blended_mem (by rw [entrainment_detrainment]; exact le_max_left _ _) (detrainment_le h0.le hD) ?_
  rw [entrainment]
  linarith

/-- **Below the cloud base the flux of momentum relative to the air around decreases linearly to zero at the ground.**
-/
theorem flux_windBelow {M F z b : K} (hM : 1e-8 ≤ M) : M * (windBelow M F z b - b) = F * z := by
  have h0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  rw [windBelow, max_eq_right hM]
  field_simp
  ring

/-- **The wind in the updraught becomes slower by 0.3 m/s, or zero.** -/
theorem abs_windSlowed (x : K) : |windSlowed x| = max 0 (|x| - 0.3) := by
  rw [windSlowed]
  rcases le_total |x| 0.3 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; simp
    · rw [abs_of_neg (not_le.1 h0)]; simp
  · rw [min_eq_right h, max_eq_right (by linarith)]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at h ⊢
      rw [mul_one, abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (not_le.1 h0)] at h ⊢
      rw [abs_of_nonpos (by linarith)]; ring

omit [IsStrictOrderedRing K] in
theorem momentumScale_anti (l M : ℕ → K) : Antitone (momentumScale l M) :=
  antitone_nat_of_succ_le fun n => by
    rw [momentumScale]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

/-- **The mass flux for the momentum empties no layer in one time step.** -/
theorem momentumScale_le {l M : ℕ → K} {n k : ℕ} (hk : k < n) (hl : 0 ≤ l k) (hM : 0 ≤ M k) :
    M k * momentumScale l M n ≤ l k := by
  refine (mul_le_mul_of_nonneg_left (momentumScale_anti l M (Nat.succ_le_of_lt hk)) hM).trans ?_
  rw [momentumScale]
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans ?_
    rw [mul_div_cancel₀ _ (hl.trans_lt h).ne']
  · have h1 : momentumScale l M k ≤ 1 := momentumScale_anti l M (Nat.zero_le k)
    exact (mul_le_of_le_one_right hM h1).trans (not_lt.1 h)

end Bjerknes.Physics

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The start and the descent of the downdraught

`CUDDRAFN` (`arpifs/phys_ec/cuddrafn.F90`, CY48R1.1) follows the downdraught of the convection scheme from level to
level. Here `m` is the mass that flows down per area and time; the program stores it with a minus sign.

* `entrained`: the air that enters between two levels. Before the limits it is a part `e` of `m`, and negative
  buoyancy adds a part `o`. The sum is at most `0.3 m`, and it is also limited by the updraught. A part `e` leaves.
* `below_le`: the downdraught grows by at most 30 % from one level to the next.
* `below_le_updraught`: **at the lower level it is at most 75 % of the updraught**, or it has only lost air on the
  way.
* `nearGround_eq`: in the lowest layers, below level `NJKT3`, no air enters, and **the mass flux decreases linearly
  with pressure to zero at the ground**. This is for a downdraught that comes from above. If it starts there, the
  program takes zero for the air that leaves, and the mass flux stays the same down to the lowest level.
* `blended_mem`: if the mass flux below is positive, humidity and dry static energy after the mixing lie between those
  of the draught and those of the air that enters.
* `rain_pos`: **the downdraught never evaporates all the precipitation** that there is, because the program ends it
  before. Later, `CUFLXN` lets more evaporate.

`CUDLFSN` (`cudlfsn.F90`) finds the level where the downdraught starts: the first one in the cloud, from the level
with the smallest static energy of saturated air down, where the downdraught may start (`Starts`). Rain makes air from
around the cloud saturated, and the same amount of cloud air is mixed in. This mixture must be heavier than the air
around it, and there must be enough precipitation.

* `rainAfterStart_gt`: **the start takes less than 5 % of the precipitation.**
* `StartsAt.unique`: the conditions on the level leave at most one.

The program divides by at least `RMFCMIN` (1e-8 kg per m² and s), so `blended_mem` is about larger mass fluxes, and it
keeps the temperature between 100 K and 400 K. The adjustment to saturation (`CUADJTQ`), and the buoyancy and kinetic
energy on the way down, are not treated. The arithmetic is exact.
-/

@[expose] public section

open Finset

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K]

/-- `-ZDMFEN` above the lowest layers: the air that enters. `m` is the mass flux at the upper level, `e` is
`ENTRDD * dz`, `o` the part for negative buoyancy, `c` is 0.3, and `u` is `0.75 * PMFU` at the lower level. -/
def entrained (c e o u m : K) : K := max (min (min (e * m + o * m) (c * m)) (u - (m - e * m))) 0

/-- `-PMFD` at the lower level, before the test of the buoyancy. -/
def below (c e o u m : K) : K := m + entrained c e o u m - e * m

variable {c e o u m : K}

theorem entrained_nonneg : 0 ≤ entrained c e o u m := le_max_right _ _

variable [IsStrictOrderedRing K]

theorem entrained_le (hc : 0 ≤ c) (hm : 0 ≤ m) : entrained c e o u m ≤ c * m :=
  max_le ((min_le_left _ _).trans (min_le_right _ _)) (mul_nonneg hc hm)

theorem below_le (hc : 0 ≤ c) (he : 0 ≤ e) (hm : 0 ≤ m) : below c e o u m ≤ (1 + c) * m := by
  have h1 := entrained_le (e := e) (o := o) (u := u) hc hm
  have h2 := mul_nonneg he hm
  unfold below
  linarith

theorem below_le_updraught : below c e o u m ≤ max u ((1 - e) * m) := by
  unfold below entrained
  rcases le_total (min (min (e * m + o * m) (c * m)) (u - (m - e * m))) 0 with h | h
  · rw [max_eq_right h]
    exact le_max_of_le_right (by linarith)
  · rw [max_eq_left h]
    have := min_le_right (min (e * m + o * m) (c * m)) (u - (m - e * m))
    exact le_max_of_le_left (by linarith)

theorem below_pos (he : e < 1) (hm : 0 < m) : 0 < below c e o u m := by
  have h1 := entrained_nonneg (c := c) (e := e) (o := o) (u := u) (m := m)
  have h2 := mul_lt_mul_of_pos_right he hm
  unfold below
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The mass flux in the lowest layers.** `p` is the pressure at the levels below level 0, where this part begins,
`ps` the surface pressure, and `m` the mass flux at level 0. -/
theorem nearGround_eq {p : ℕ → K} {ps : K} (h : ps - p 0 ≠ 0) (k : ℕ) :
    m - ∑ j ∈ range k, m * (p (j + 1) - p j) / (ps - p 0) = m * ((ps - p k) / (ps - p 0)) := by
  rw [← sum_div, ← mul_sum, sum_range_sub]
  field_simp
  ring

/-- `PQD`, and `RCPD * PTD + PGEOH`, after the mixing: the flux at the lower level divided by the mass flux. `a` belongs
to the draught at the upper level and `b` to the air that enters, `x` enters and `d` leaves. -/
def blended (m x d a b : K) : K := (m * a + x * b - d * a) / (m + x - d)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The air that leaves does not change what the draught is made of. -/
theorem blended_eq {x d a b : K} (h : m + x - d ≠ 0) : blended m x d a b = a + x / (m + x - d) * (b - a) := by
  unfold blended
  field_simp
  ring

theorem blended_mem {x d a b : K} (hx : 0 ≤ x) (hd : d ≤ m) (h : 0 < m + x - d) :
    min a b ≤ blended m x d a b ∧ blended m x d a b ≤ max a b := by
  have h0 : 0 ≤ m - d := sub_nonneg.2 hd
  unfold blended
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) h0, mul_le_mul_of_nonneg_left (min_le_right a b) hx]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) h0, mul_le_mul_of_nonneg_left (le_max_right a b) hx]

/-- `-PMFD` after the test: the draught ends where it is not heavier than the air around it (`b` is the difference), or
where the precipitation `r` is not more than what would evaporate. `q` is what one unit of mass evaporates, `-ZCOND`. -/
def surviving (b r q m : K) : K := if 0 ≤ b ∨ r ≤ m * q then 0 else m

omit [IsStrictOrderedRing K] in
/-- `PRFL` stays positive. -/
theorem rain_pos [AddLeftStrictMono K] {b r q : K} (hr : 0 < r) : 0 < r - surviving b r q m * q := by
  unfold surviving
  split_ifs with h
  · simpa using hr
  · exact sub_pos.2 (not_le.1 fun h' => h (Or.inr h'))

/-! ### Where the downdraught starts -/

/-- `PTD` and `PQD`: temperature or humidity of the mixture, from that of the updraught, `x`, and that of the air around
it after rain made it saturated, `y`. -/
def startMix (x y : K) : K := (x + y) / 2

/-- `ZBUO`: the difference in virtual temperature between the mixture and the air around it. `T` and `q` belong to the
updraught, `Tw` and `qw` to the saturated air, and `Te` and `qe` to the air around. `R` is `RETV`. -/
def startBuoyancy (R T q Tw qw Te qe : K) : K :=
  startMix T Tw * (1 + R * startMix q qw) - Te * (1 + R * qe)

/-- `PMFD`, `PMFDS` and `PMFDQ` at the start, for `x` equal to 1, to the dry static energy and to the humidity of the
mixture. `M` is the mass flux of the updraught at the cloud base and `c` is `RMFDEPS`. -/
def startFlux (c M x : K) : K := -(c * M) * x

/-- Whether the downdraught may start at a level. `b` is the difference in virtual temperature between the mixture and
the air around it, `r` the precipitation, `m` the mass flux, 30 % of that of the updraught at the cloud base, and `q`
how much vapour the air around must take up to be saturated, `-ZCOND`. -/
def Starts (b r m q : K) : Prop := b < 0 ∧ 10 * (m * q) < r

/-- `PRFL` after the start. Half of the mixture is air from around the cloud. -/
def rainAfterStart (r m q : K) : K := r - m * q / 2

/-- **The start takes less than 5 % of the precipitation.** -/
theorem rainAfterStart_gt {b r q : K} (h : Starts b r m q) : 19 / 20 * r < rainAfterStart r m q := by
  have := h.2
  unfold rainAfterStart
  linarith

theorem rainAfterStart_le {r q : K} (hm : 0 ≤ m) (hq : 0 ≤ q) : rainAfterStart r m q ≤ r := by
  have := mul_nonneg hm hq
  unfold rainAfterStart
  linarith

/-- `IHSMIN`: the first of the levels 3 to `n - 2` where the static energy `h` of saturated air is smallest. -/
def IsLowest (n : ℕ) (h : ℕ → K) (k : ℕ) : Prop :=
  (3 ≤ k ∧ k + 2 ≤ n) ∧ ∀ j, 3 ≤ j → j + 2 ≤ n → h k ≤ h j ∧ (j < k → h k < h j)

/-- `KDTOP`: the first of the levels 3 to `n - 3` that is not above the level `low`, lies between the levels `top` and
`base` of the cloud, and where the downdraught may start. This is for a column with convection and precipitation. -/
def StartsAt (n low top base : ℕ) (b q : ℕ → K) (r m : K) (k : ℕ) : Prop :=
  let may j := (3 ≤ j ∧ j + 3 ≤ n) ∧ low ≤ j ∧ (top < j ∧ j < base) ∧ Starts (b j) r m (q j)
  may k ∧ ∀ j < k, ¬may j

omit [Field K] [IsStrictOrderedRing K] in
theorem IsLowest.unique {n i k : ℕ} {h : ℕ → K} (hi : IsLowest n h i) (hk : IsLowest n h k) : i = k := by
  rcases lt_trichotomy i k with l | l | l
  · exact absurd ((hk.2 i hi.1.1 hi.1.2).2 l) (not_lt.2 (hi.2 k hk.1.1 hk.1.2).1)
  · exact l
  · exact absurd ((hi.2 k hk.1.1 hk.1.2).2 l) (not_lt.2 (hk.2 i hi.1.1 hi.1.2).1)

omit [IsStrictOrderedRing K] in
theorem StartsAt.unique {n low top base i k : ℕ} {b q : ℕ → K} {r : K} (hi : StartsAt n low top base b q r m i)
    (hk : StartsAt n low top base b q r m k) : i = k :=
  le_antisymm (not_lt.1 fun l => hi.2 k l hk.1) (not_lt.1 fun l => hk.2 i l hi.1)

end Bjerknes.Physics

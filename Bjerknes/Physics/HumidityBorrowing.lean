module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Borrowing water vapour from the layer below

Dynamics and physics can leave too little water vapour in a layer, even less than none. OpenIFS repairs this at the end
of the physics with `QNEGAT` (`arpifs/phys_ec/qnegat.F90`, CY48R1.1). It goes from the top down. A layer with less
specific humidity than a small minimum is raised to the minimum, and the water for it is taken from the layer below.
That layer is then checked in turn. The bottom layer has nothing below it, so what it needs is created.

* `repaired_ge`: **afterwards every layer has at least the minimum.**
* `repaired_total`: **the column gains exactly what the bottom layer needs**, and otherwise keeps its water.
* `need_eq_max`: this amount is the largest shortage of a block of layers that ends at the bottom, or zero if no such
  block has a shortage.
* `repaired_total_eq_iff`: so the column keeps its water exactly if every such block has at least the minimum on
  average, weighted by mass. Plenty of water above does not help (`BjerknesTest/HumidityBorrowing.lean` has an example).
* `need_le`: **no other repair that moves water only upwards creates less.** `QNEGAT` is such a repair
  (`repaired_up`).
* `repaired_eq_self`: if no layer is short, nothing changes.

Everything is in exact arithmetic. The minimum is 1e-8 in the program (`REPQMI`).
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

section Defs

variable {K : Type*} [Field K] [LinearOrder K]

/-- `PQE` after the work on the layer above: the tendency of humidity in layer `k`, where `e` is the tendency before the
repair. Layers count from 0 at the top. Layer `k` has the humidity `q k` before the time step `dt` and the pressure
difference `dp k`. -/
def lowered (qmin dt : K) (q dp e : ℕ → K) : ℕ → K
  | 0 => e 0
  | k + 1 => e (k + 1)
      - 1 / dt * max 0 (qmin - (q k + dt * lowered qmin dt q dp e k)) * dp k / dp (k + 1)

/-- `ZDQ`: what brings the lowered tendency of layer `k` back to the minimum. -/
def raise (qmin dt : K) (q dp e : ℕ → K) (k : ℕ) : K :=
  1 / dt * max 0 (qmin - (q k + dt * lowered qmin dt q dp e k))

/-- `QNEGAT`: the tendency after the repair. The program returns the difference from `e`. -/
def repaired (qmin dt : K) (q dp e : ℕ → K) (k : ℕ) : K := lowered qmin dt q dp e k + raise qmin dt q dp e k

/-- The flux `PFCQNG` at the lower boundary of layer `k`, positive downwards, for gravity `g`. -/
def repairFlux (g qmin dt : K) (q dp e : ℕ → K) : ℕ → K
  | 0 => -(repaired qmin dt q dp e 0 - e 0) * dp 0 / g
  | k + 1 => -(repaired qmin dt q dp e (k + 1) - e (k + 1)) * dp (k + 1) / g + repairFlux g qmin dt q dp e k

end Defs

variable {qmin dt : ℝ} {q dp e : ℕ → ℝ}

/-- The water that layer `k` needs from below, in units of pressure times humidity. -/
noncomputable def need (qmin dt : ℝ) (q dp e : ℕ → ℝ) (k : ℕ) : ℝ := dt * dp k * raise qmin dt q dp e k

/-- The shortage of layer `k` before the repair; negative if it has more than the minimum. -/
def shortage (qmin dt : ℝ) (q dp e : ℕ → ℝ) (k : ℕ) : ℝ := dp k * (qmin - (q k + dt * e k))

/-- **Every layer has at least the minimum afterwards.** -/
theorem repaired_ge (ht : 0 < dt) (k : ℕ) : qmin ≤ q k + dt * repaired qmin dt q dp e k := by
  have h := le_max_right 0 (qmin - (q k + dt * lowered qmin dt q dp e k))
  have : dt * repaired qmin dt q dp e k
      = dt * lowered qmin dt q dp e k + max 0 (qmin - (q k + dt * lowered qmin dt q dp e k)) := by
    rw [repaired, raise]
    field_simp
  linarith

theorem need_nonneg (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (k : ℕ) : 0 ≤ need qmin dt q dp e k := by
  have := hp k
  unfold need raise
  positivity

theorem need_zero (ht : 0 < dt) (hp : ∀ k, 0 < dp k) :
    need qmin dt q dp e 0 = max 0 (shortage qmin dt q dp e 0) := by
  rw [need, raise, lowered, shortage, mul_comm dt, mul_assoc, ← mul_assoc dt, mul_one_div_cancel ht.ne', one_mul,
    mul_max_of_nonneg _ _ (hp 0).le, mul_zero]

/-- A layer needs its own shortage and what the layer above took, unless it has enough for both. -/
theorem need_succ (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (k : ℕ) :
    need qmin dt q dp e (k + 1) = max 0 (need qmin dt q dp e k + shortage qmin dt q dp e (k + 1)) := by
  have h := (hp (k + 1)).ne'
  have l : lowered qmin dt q dp e (k + 1) = e (k + 1) - raise qmin dt q dp e k * dp k / dp (k + 1) := rfl
  rw [need, raise, mul_comm dt, mul_assoc, ← mul_assoc dt, mul_one_div_cancel ht.ne', one_mul,
    mul_max_of_nonneg _ _ (hp _).le, mul_zero, l, need, shortage]
  congr 1
  field_simp
  ring

/-- **The layers down to `n` gain exactly what layer `n` needs.** For the whole column that is what is created in the
bottom layer. -/
theorem repaired_total (hp : ∀ k, 0 < dp k) (n : ℕ) :
    ∑ k ∈ range (n + 1), dp k * (q k + dt * repaired qmin dt q dp e k)
      = ∑ k ∈ range (n + 1), dp k * (q k + dt * e k) + need qmin dt q dp e n := by
  induction n with
  | zero => simp [repaired, lowered, need]; ring
  | succ n ih =>
    have h := (hp (n + 1)).ne'
    have l : lowered qmin dt q dp e (n + 1) = e (n + 1) - raise qmin dt q dp e n * dp n / dp (n + 1) := rfl
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1), repaired, l, need, need]
    field_simp
    ring

/-- Minus the flux is the water that moves up through the lower boundary of layer `k`, per unit of time. At the ground
it is the water that is created. -/
theorem repairFlux_eq {g : ℝ} (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (n : ℕ) :
    repairFlux g qmin dt q dp e n = -need qmin dt q dp e n / (g * dt) := by
  have s : ∀ n, repairFlux g qmin dt q dp e n
      = -(∑ k ∈ range (n + 1), dp k * (repaired qmin dt q dp e k - e k)) / g := fun n => by
    induction n with
    | zero => simp [repairFlux]; ring
    | succ n ih => rw [repairFlux, ih, sum_range_succ _ (n + 1)]; ring
  have t := repaired_total (qmin := qmin) (dt := dt) (q := q) (e := e) hp n
  have d : need qmin dt q dp e n = dt * ∑ k ∈ range (n + 1), dp k * (repaired qmin dt q dp e k - e k) := by
    rw [← sub_eq_iff_eq_add'.2 t, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [s, d, neg_div, neg_div, mul_comm g, mul_div_mul_left _ _ ht.ne']

/-- `QNEGAT` moves water only upwards. -/
theorem repaired_up (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (n : ℕ) :
    0 ≤ ∑ k ∈ range (n + 1), dp k * (q k + dt * repaired qmin dt q dp e k - (q k + dt * e k)) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [repaired_total hp, add_sub_cancel_left]
  exact need_nonneg ht hp n

/-- A block of layers from `j` to `n` never has a larger shortage than layer `n` needs in the end. -/
theorem shortage_le_need (ht : 0 < dt) (hp : ∀ k, 0 < dp k) {j n : ℕ} (h : j ≤ n) :
    ∑ k ∈ Ico j (n + 1), shortage qmin dt q dp e k ≤ need qmin dt q dp e n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, sum_singleton]
    cases j with
    | zero => exact need_zero ht hp ▸ le_max_right _ _
    | succ j =>
      rw [need_succ ht hp]
      exact le_max_of_le_right (le_add_of_nonneg_left (need_nonneg ht hp j))
  | succ n h ih =>
    rw [sum_Ico_succ_top (by omega), need_succ ht hp]
    exact le_max_of_le_right (by linarith)

/-- **What is created is the largest shortage of a block that ends at the bottom**, or zero. -/
theorem need_eq_max (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (n : ℕ) :
    need qmin dt q dp e n
      = max 0 ((range (n + 1)).sup' ⟨0, by simp⟩ fun j => ∑ k ∈ Ico j (n + 1), shortage qmin dt q dp e k) := by
  refine le_antisymm ?_ (max_le (need_nonneg ht hp n) (sup'_le _ _ fun j hj => ?_))
  · have : need qmin dt q dp e n = 0
        ∨ ∃ j ≤ n, need qmin dt q dp e n = ∑ k ∈ Ico j (n + 1), shortage qmin dt q dp e k := by
      induction n with
      | zero =>
        rw [need_zero ht hp]
        rcases max_choice 0 (shortage qmin dt q dp e 0) with h | h
        · exact .inl h
        · exact .inr ⟨0, le_rfl, by simp [h]⟩
      | succ n ih =>
        rw [need_succ ht hp]
        rcases max_choice 0 (need qmin dt q dp e n + shortage qmin dt q dp e (n + 1)) with h | h
        · exact .inl h
        · rw [h]
          rcases ih with h0 | ⟨j, hj, hs⟩
          · exact .inr ⟨n + 1, le_rfl, by simp [h0]⟩
          · exact .inr ⟨j, by omega, by rw [sum_Ico_succ_top (by omega), hs]⟩
    rcases this with h | ⟨j, hj, h⟩
    · exact h ▸ le_max_left _ _
    · rw [h]
      exact le_max_of_le_right
        (le_sup' (fun j => ∑ k ∈ Ico j (n + 1), shortage qmin dt q dp e k) (mem_range.2 (by omega)))
  · exact shortage_le_need ht hp (by simpa [Nat.lt_succ_iff] using hj)

/-- **The column keeps its water exactly if no block of layers that ends at the bottom has a shortage.** -/
theorem repaired_total_eq_iff (ht : 0 < dt) (hp : ∀ k, 0 < dp k) (n : ℕ) :
    ∑ k ∈ range (n + 1), dp k * (q k + dt * repaired qmin dt q dp e k)
        = ∑ k ∈ range (n + 1), dp k * (q k + dt * e k)
      ↔ ∀ j ≤ n, ∑ k ∈ Ico j (n + 1), shortage qmin dt q dp e k ≤ 0 := by
  rw [repaired_total hp, add_eq_left]
  refine ⟨fun h j hj => h ▸ shortage_le_need ht hp hj, fun h => ?_⟩
  rw [need_eq_max ht hp, max_eq_left]
  exact sup'_le _ _ fun j hj => h j (by simpa [Nat.lt_succ_iff] using hj)

/-- **No other repair that moves water only upwards creates less.** Let `y` be the humidity after another repair, at
least the minimum in every layer. Water moves only upwards if the layers above any level, the ground included, never
lose water in total. -/
theorem need_le (ht : 0 < dt) (hp : ∀ k, 0 < dp k) {y : ℕ → ℝ} {n : ℕ} (hy : ∀ k ≤ n, qmin ≤ y k)
    (up : ∀ k ≤ n, 0 ≤ ∑ i ∈ range (k + 1), dp i * (y i - (q i + dt * e i))) :
    need qmin dt q dp e n ≤ ∑ i ∈ range (n + 1), dp i * (y i - (q i + dt * e i)) := by
  have s : ∀ k ≤ n, shortage qmin dt q dp e k ≤ dp k * (y k - (q k + dt * e k)) := fun k hk =>
    mul_le_mul_of_nonneg_left (by linarith [hy k hk]) (hp k).le
  have key : ∀ k ≤ n, need qmin dt q dp e k ≤ ∑ i ∈ range (k + 1), dp i * (y i - (q i + dt * e i)) := fun k hk => by
    induction k with
    | zero =>
      rw [need_zero ht hp]
      exact max_le (up 0 hk) (by simpa using s 0 hk)
    | succ k ih =>
      rw [need_succ ht hp]
      refine max_le (up _ hk) ?_
      rw [sum_range_succ]
      exact add_le_add (ih (by omega)) (s _ hk)
  exact key n le_rfl

/-- **If no layer is short, nothing changes.** -/
theorem repaired_eq_self (h : ∀ k, qmin ≤ q k + dt * e k) (k : ℕ) :
    repaired qmin dt q dp e k = e k := by
  have l : ∀ k, lowered qmin dt q dp e k = e k ∧ raise qmin dt q dp e k = 0 := fun k => by
    have r : ∀ k, lowered qmin dt q dp e k = e k → raise qmin dt q dp e k = 0 := fun k hk => by
      rw [raise, hk, max_eq_left (by linarith [h k]), mul_zero]
    induction k with
    | zero => exact ⟨rfl, r 0 rfl⟩
    | succ k ih =>
      have : lowered qmin dt q dp e (k + 1) = e (k + 1) := by
        change e (k + 1) - raise qmin dt q dp e k * dp k / dp (k + 1) = _
        rw [ih.2]; simp
      exact ⟨this, r _ this⟩
  rw [repaired, (l k).1, (l k).2, add_zero]

end Bjerknes.Physics

module

public import Bjerknes.Column.LayerOperator
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The B-splines of OpenIFS span the spline spaces used here

`SUVFE_KNOT`, `SUVFE_BASIS`, `SUVFE_CPSPLINES` and `SUVFE_IMPLICITBC` (`arpifs/setup/`, CY48R1.1) build
cubic B-splines on `[0, 1]` with the recursion of Cox and de Boor. Four knots lie at each end. This file
writes them for the default settings and shows that they span the spaces of `LayerOperator`.

* `inputKnots_eq`, `outputKnots_eq`: the formula of the program puts the knots at the full
  levels except the first and the last, or halfway between neighbouring full levels.
* `bspline_eq`: a B-spline is a polynomial plus one truncated power for each interior knot among its
  own knots.
* `span_inputSpline`, `span_outputSpline`: the spaces are the same.
* `programOperator_eq`: so the program's construction gives `layerOperator`, in exact arithmetic.

The program samples each B-spline at four points of every interval between knots and stores the cubic
through them. In exact arithmetic that is the same function, so the recursion is the definition here. A
B-spline is continued beyond the column by its end polynomials.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset Set

/-- Knots: four at 0, then `τ 0, ..., τ (m - 1)`, then 1. Indices start at 0. -/
def knots (m : ℕ) (τ : ℕ → ℝ) (i : ℕ) : ℝ := if i < 4 then 0 else if i < m + 4 then τ (i - 4) else 1

/-- B-spline number `i` of degree `p` with `m` interior knots (`SUVFE_BASIS`; its order is `p + 1`). The
knots are those of cubic splines, so `p = 3` gives the splines of the program and smaller `p` the
intermediate steps of its recursion. Degree 0 is 1 on one interval between neighbouring knots. The first
and the last interval are extended to infinity, so at the surface the last cubic spline is 1, which the
program sets by hand. Lean takes `x / 0 = 0`, where the program skips the term. -/
noncomputable def bspline (m : ℕ) (τ : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, s =>
    if 3 ≤ i ∧ i ≤ m + 3 ∧ (i = 3 ∨ knots m τ i ≤ s) ∧ (i = m + 3 ∨ s < knots m τ (i + 1)) then 1 else 0
  | p + 1, i, s =>
    (s - knots m τ i) / (knots m τ (i + p + 1) - knots m τ i) * bspline m τ p i s
      + (knots m τ (i + p + 2) - s) / (knots m τ (i + p + 2) - knots m τ (i + 1))
        * bspline m τ p (i + 1) s

/-- The interior knots increase and lie inside the column. -/
structure IsKnots (m : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : ∀ j < m, 0 < τ j
  lt_one : ∀ j < m, τ j < 1
  lt : ∀ i j, i < j → j < m → τ i < τ j

variable {m : ℕ} {τ : ℕ → ℝ}

/-- `(s - τ)ᵖ` from `τ` on, and zero before. -/
noncomputable def truncatedPower (p : ℕ) (τ s : ℝ) : ℝ := if s < τ then 0 else (s - τ) ^ p

theorem truncatedPower_three (τ : ℝ) : truncatedPower 3 τ = truncatedCube τ := by
  funext s
  unfold truncatedPower
  split_ifs with h
  · rw [truncatedCube_of_le h.le]
  · rw [truncatedCube_of_ge (not_lt.1 h)]

theorem truncatedPower_succ (p : ℕ) (τ s : ℝ) :
    (s - τ) * truncatedPower p τ s = truncatedPower (p + 1) τ s := by
  unfold truncatedPower
  split_ifs <;> ring

/-- The polynomial of a B-spline on the first interval. -/
noncomputable def firstPiece (m : ℕ) (τ : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, _ => if i = 3 then 1 else 0
  | p + 1, i, s =>
    (s - knots m τ i) / (knots m τ (i + p + 1) - knots m τ i) * firstPiece m τ p i s
      + (knots m τ (i + p + 2) - s) / (knots m τ (i + p + 2) - knots m τ (i + 1))
        * firstPiece m τ p (i + 1) s

/-- Product of `1 / (t k - t J)` over the other knots `k` of B-spline `i`, or 0 if `J` is not one of
its knots. -/
noncomputable def knotWeight (t : ℕ → ℝ) (p i J : ℕ) : ℝ :=
  if J ∈ Finset.Icc i (i + p + 1) then ∏ k ∈ (Finset.Icc i (i + p + 1)).erase J, (t k - t J)⁻¹ else 0

theorem knotWeight_left {t : ℕ → ℝ} {p i J : ℕ} (h : ∀ k, k ≠ J → t k ≠ t J) :
    knotWeight t p i J = knotWeight t (p + 1) i J * (t (i + p + 2) - t J) := by
  have hI : Finset.Icc i (i + (p + 1) + 1) = insert (i + p + 2) (Finset.Icc i (i + p + 1)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : i + p + 2 ∉ Finset.Icc i (i + p + 1) := by simp
  unfold knotWeight
  rw [hI]
  by_cases hJ : J = i + p + 2
  · subst hJ
    simp
  · have hs : t (i + p + 2) - t J ≠ 0 := sub_ne_zero.2 (h _ (Ne.symm hJ))
    by_cases hm : J ∈ Finset.Icc i (i + p + 1)
    · rw [ite_eq_left hm, ite_eq_left (Finset.mem_insert_of_mem hm),
        Finset.erase_insert_of_ne (Ne.symm hJ), prod_insert (by simp), mul_comm (_⁻¹), mul_assoc,
        inv_mul_cancel₀ hs, mul_one]
    · rw [ite_eq_right hm, ite_eq_right (by simp only [Finset.mem_insert, not_or]; exact ⟨hJ, hm⟩),
        zero_mul]

theorem knotWeight_right {t : ℕ → ℝ} {p i J : ℕ} (h : ∀ k, k ≠ J → t k ≠ t J) :
    knotWeight t p (i + 1) J = knotWeight t (p + 1) i J * (t i - t J) := by
  have hI : Finset.Icc i (i + (p + 1) + 1) = insert i (Finset.Icc (i + 1) (i + 1 + p + 1)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold knotWeight
  rw [hI]
  by_cases hJ : J = i
  · subst hJ
    simp
  · have hs : t i - t J ≠ 0 := sub_ne_zero.2 (h _ (Ne.symm hJ))
    by_cases hm : J ∈ Finset.Icc (i + 1) (i + 1 + p + 1)
    · rw [ite_eq_left hm, ite_eq_left (Finset.mem_insert_of_mem hm),
        Finset.erase_insert_of_ne (Ne.symm hJ), prod_insert (by simp), mul_comm (_⁻¹), mul_assoc,
        inv_mul_cancel₀ hs, mul_one]
    · rw [ite_eq_right hm, ite_eq_right (by simp only [Finset.mem_insert, not_or]; exact ⟨hJ, hm⟩),
        zero_mul]

namespace IsKnots

theorem knots_interior {j : ℕ} (hj : j < m) : knots m τ (j + 4) = τ j := by
  rw [knots, ite_eq_right (by omega), ite_eq_left (by omega)]
  rfl

theorem monotone (h : IsKnots m τ) : Monotone (knots m τ) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold knots
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact (h.pos _ (by omega)).le
  · exact zero_le_one
  · omega
  · exact (h.lt _ _ (by omega) (by omega)).le
  · exact (h.lt_one _ (by omega)).le
  · omega
  · omega
  · exact le_rfl

/-- An interior knot differs from every other knot. -/
theorem lt_iff (h : IsKnots m τ) {j : ℕ} (hj : j < m) :
    (∀ k < j + 4, knots m τ k < knots m τ (j + 4)) ∧ ∀ k > j + 4, knots m τ (j + 4) < knots m τ k := by
  rw [knots_interior hj]
  constructor <;> intro k hk <;> unfold knots <;> split_ifs with h1 h2
  · exact h.pos j hj
  · exact h.lt _ _ (by omega) hj
  · omega
  · omega
  · exact h.lt _ _ (by omega) (by omega)
  · exact h.lt_one j hj

theorem ne (h : IsKnots m τ) {j : ℕ} (hj : j < m) (k : ℕ) (hk : k ≠ j + 4) :
    knots m τ k ≠ knots m τ (j + 4) := by
  rcases lt_or_gt_of_ne hk with h' | h'
  · exact ((h.lt_iff hj).1 k h').ne
  · exact ((h.lt_iff hj).2 k h').ne'

/-- Division by the length of the support cancels, also where the program skips the term. -/
theorem div_mul_weight (h : IsKnots m τ) {j : ℕ} (hj : j < m) (p i : ℕ) (a : ℝ) :
    a / (knots m τ (i + p + 1) - knots m τ i)
        * ((knots m τ (i + p + 1) - knots m τ i) * knotWeight (knots m τ) p i (j + 4))
      = a * knotWeight (knots m τ) p i (j + 4) := by
  by_cases hm : j + 4 ∈ Finset.Icc i (i + p + 1)
  · have hlt : knots m τ i < knots m τ (i + p + 1) := by
      rw [Finset.mem_Icc] at hm
      rcases hm.1.eq_or_lt with h' | h'
      · rw [h']
        exact (h.lt_iff hj).2 _ (by omega)
      · exact ((h.lt_iff hj).1 _ h').trans_le (h.monotone hm.2)
    have := (sub_pos.2 hlt).ne'
    field_simp
  · rw [knotWeight, ite_eq_right hm]
    simp

end IsKnots

/-- Degree 0: a step up at the left knot and a step down at the right one. -/
private theorem bspline_zero (h : IsKnots m τ) (i : ℕ) (s : ℝ) :
    bspline m τ 0 i s = firstPiece m τ 0 i s + ∑ j ∈ range m,
      (knots m τ (i + 0 + 1) - knots m τ i) * knotWeight (knots m τ) 0 i (j + 4)
        * truncatedPower 0 (τ j) s := by
  have term : ∀ j ∈ range m, (knots m τ (i + 0 + 1) - knots m τ i)
      * knotWeight (knots m τ) 0 i (j + 4) * truncatedPower 0 (τ j) s
      = (if j + 4 = i then truncatedPower 0 (knots m τ i) s else 0)
        - if j + 4 = i + 1 then truncatedPower 0 (knots m τ (i + 1)) s else 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hI : Finset.Icc i (i + 0 + 1) = {i, i + 1} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    unfold knotWeight
    rw [hI]
    by_cases h1 : j + 4 = i
    · subst h1
      have hne := sub_ne_zero.2 (h.ne hj (j + 4 + 1) (by omega))
      have he : ({j + 4, j + 4 + 1} : Finset ℕ).erase (j + 4) = {j + 4 + 1} := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [he, IsKnots.knots_interior hj] at *
      simp [hne]
    · by_cases h2 : j + 4 = i + 1
      · have hne := sub_ne_zero.2 (h.ne hj i (by omega))
        have he : ({i, i + 1} : Finset ℕ).erase (i + 1) = {i} := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hτ : τ j = knots m τ (i + 1) := by rw [← h2, IsKnots.knots_interior hj]
        rw [h2] at hne
        rw [hτ, h2, he]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ite_true, add_zero]
        rw [Finset.prod_singleton, ite_eq_right (by omega), zero_sub, ← neg_sub (knots m τ i), neg_mul,
          mul_inv_cancel₀ hne, neg_one_mul]
      · rw [ite_eq_right (by simp; omega), ite_eq_right h1, ite_eq_right h2]
        simp
  have pick (a : ℕ) (x : ℝ) : ∑ j ∈ range m, (if j + 4 = a then x else 0)
      = if 4 ≤ a ∧ a < m + 4 then x else 0 := by
    by_cases ha : 4 ≤ a ∧ a < m + 4
    · rw [ite_eq_left ha, sum_eq_single (a - 4) (fun j _ hj => ite_eq_right (by omega))
        fun hn => absurd (Finset.mem_range.2 (by omega)) hn, ite_eq_left (by omega)]
    · rw [ite_eq_right ha]
      exact sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.1 hj; omega)
  rw [sum_congr rfl term, sum_sub_distrib, pick, pick, bspline, firstPiece]
  have mono : knots m τ i ≤ knots m τ (i + 1) := h.monotone (Nat.le_succ i)
  simp only [truncatedPower, pow_zero]
  rcases lt_trichotomy i 3 with hi | rfl | hi
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp
  · by_cases hm : m = 0
    · subst hm
      simp
    · have : 3 + 1 < m + 4 := by omega
      by_cases hs : s < knots m τ (3 + 1) <;> simp [hs, this, hm]
  · by_cases h3 : i ≤ m + 3
    · have e1 : i < m + 4 := by omega
      by_cases h4 : i = m + 3
      · subst h4
        by_cases hs : s < knots m τ (m + 3)
        · simp [hs, not_le.2 hs, show m ≠ 0 by omega]
        · simp [hs, not_lt.1 hs, show m ≠ 0 by omega, show 1 ≤ m by omega]
      · have e2 : i + 1 < m + 4 := by omega
        by_cases hs : s < knots m τ i
        · have hs' := hs.trans_le mono
          simp [hs, hs', not_le.2 hs, show i ≠ 3 by omega]
        · by_cases hs' : s < knots m τ (i + 1) <;>
            simp [hs, hs', not_lt.1 hs, h3, h4, e1, e2, show 3 ≤ i by omega, show 4 ≤ i by omega,
              show i ≠ 3 by omega]
    · simp [show ¬ i < m + 4 by omega, show ¬ i + 1 < m + 4 by omega, h3, show i ≠ 3 by omega]

/-- **A B-spline is a polynomial plus truncated powers** at the interior knots. -/
theorem bspline_eq (h : IsKnots m τ) (p i : ℕ) (s : ℝ) :
    bspline m τ p i s = firstPiece m τ p i s + ∑ j ∈ range m,
      (knots m τ (i + p + 1) - knots m τ i) * knotWeight (knots m τ) p i (j + 4)
        * truncatedPower p (τ j) s := by
  induction p generalizing i with
  | zero => exact bspline_zero h i s
  | succ p ih =>
    rw [bspline, firstPiece, ih, ih, mul_add, mul_add, mul_sum, mul_sum]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have e1 := h.div_mul_weight hj p i (s - knots m τ i)
    have e2 := h.div_mul_weight hj p (i + 1) (knots m τ (i + p + 2) - s)
    rw [show i + 1 + p + 1 = i + p + 2 by omega] at e2 ⊢
    rw [← mul_assoc, e1, ← mul_assoc (_ / _), e2, knotWeight_left (h.ne hj),
      knotWeight_right (h.ne hj), IsKnots.knots_interior hj, ← truncatedPower_succ,
      show i + (p + 1) + 1 = i + p + 2 by omega]
    ring

/-- The first pieces of the cubic B-splines: number `i` starts with the power `i`. -/
theorem firstPiece_three (h : IsKnots m τ) : ∃ c : ℕ → ℕ → ℝ,
    (∀ i s, firstPiece m τ 3 i s = cub (c i 0) (c i 1) (c i 2) (c i 3) s) ∧
      (∀ i k, k < i → c i k = 0) ∧ ∀ i < 4, c i i ≠ 0 := by
  have hk (i : ℕ) (hi : i < 4) : knots m τ i = 0 := ite_eq_left hi
  have hp (i : ℕ) (hi : 4 ≤ i) : knots m τ i ≠ 0 := by
    unfold knots
    split_ifs with h1 h2
    · omega
    · exact (h.pos _ (by omega)).ne'
    · exact one_ne_zero
  have ha := hp 4 le_rfl
  have hb := hp 5 (by omega)
  have hc := hp 6 (by omega)
  set α := (knots m τ 4)⁻¹ with hα
  set β := (knots m τ 5)⁻¹ with hβ
  set γ := (knots m τ 6)⁻¹ with hγ
  refine ⟨fun i k => match i, k with
    | 0, 0 => 1
    | 0, 1 => -3 * α
    | 0, 2 => 3 * α ^ 2
    | 0, 3 => -α ^ 3
    | 1, 1 => 3 * α
    | 1, 2 => -3 * α ^ 2 - 3 * α * β
    | 1, 3 => α ^ 3 + α ^ 2 * β + α * β ^ 2
    | 2, 2 => 3 * α * β
    | 2, 3 => -α ^ 2 * β - α * β ^ 2 - α * β * γ
    | 3, 3 => α * β * γ
    | _, _ => 0, ?_, ?_, ?_⟩
  · intro i s
    have zero : ∀ p j, 4 ≤ j → firstPiece m τ p j s = 0 := by
      intro p
      induction p with
      | zero => intro j hj; exact ite_eq_right (by omega)
      | succ p ih => intro j hj; rw [firstPiece, ih j hj, ih (j + 1) (by omega)]; ring
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [firstPiece, cub, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega),
        hk 3 (by omega), Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, sub_zero, zero_add,
        hα, hβ, hγ]
      field_simp
      ring
    | i + 4 => rw [zero 3 (i + 4) (by omega)]; simp [cub]
  · intro i k hki
    match i, k with
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => rfl
    | i + 4, k => rfl
  · intro i hi
    have := inv_ne_zero ha
    have := inv_ne_zero hb
    have := inv_ne_zero hc
    interval_cases i <;> simp [hα, hβ, hγ, ha, hb, hc]

/-- **The cubic B-splines are linearly independent on the column.** -/
theorem bspline_independent (h : IsKnots m τ) {y : ℕ → ℝ}
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ∑ i ∈ range (m + 4), y i * bspline m τ 3 i s = 0) :
    ∀ i < m + 4, y i = 0 := by
  obtain ⟨c, hc, hc0, hcd⟩ := firstPiece_three h
  let w (i j : ℕ) : ℝ := (knots m τ (i + 3 + 1) - knots m τ i) * knotWeight (knots m τ) 3 i (j + 4)
  have expand (s : ℝ) : ∑ i ∈ range (m + 4), y i * bspline m τ 3 i s
      = cub (∑ i ∈ range (m + 4), y i * c i 0) (∑ i ∈ range (m + 4), y i * c i 1)
          (∑ i ∈ range (m + 4), y i * c i 2) (∑ i ∈ range (m + 4), y i * c i 3) s
        + ∑ j ∈ range m, (∑ i ∈ range (m + 4), y i * w i j) * truncatedCube (τ j) s := by
    simp only [bspline_eq h, hc, truncatedPower_three, mul_add, sum_add_distrib, cub, sum_mul,
      mul_sum]
    congr 1
    · simp only [mul_assoc]
    · rw [sum_comm]
      simp only [w, mul_assoc]
  simp only [expand] at hy
  obtain ⟨⟨e0, e1, e2, e3⟩, hb⟩ := coefficients_eq_zero h.pos h.lt_one h.lt hy
  have one (k : ℕ) (hk : k < 4) (e : ∑ i ∈ range (m + 4), y i * c i k = 0)
      (before : ∀ i < k, y i = 0) : y k = 0 := by
    rw [sum_eq_single k (fun i _ hi => ?_) fun hn => absurd (Finset.mem_range.2 (by omega)) hn] at e
    · exact (mul_eq_zero.1 e).resolve_right (hcd k hk)
    · rcases lt_or_gt_of_ne hi with h' | h'
      · rw [before i h', zero_mul]
      · rw [hc0 i k h', mul_zero]
  have y0 := one 0 (by omega) e0 (by omega)
  have y1 := one 1 (by omega) e1 (by intro i hi; interval_cases i; exact y0)
  have y2 := one 2 (by omega) e2 (by intro i hi; interval_cases i; exacts [y0, y1])
  have y3 := one 3 (by omega) e3 (by intro i hi; interval_cases i; exacts [y0, y1, y2])
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i with
    | 0 => exact y0
    | 1 => exact y1
    | 2 => exact y2
    | 3 => exact y3
    | j + 4 =>
      have hj : j < m := by omega
      have e := hb j hj
      rw [sum_eq_single (j + 4) (fun i hi' hne => ?_)
        fun hn => absurd (Finset.mem_range.2 (by omega)) hn] at e
      · refine (mul_eq_zero.1 e).resolve_right (mul_ne_zero ?_ ?_)
        · exact (sub_pos.2 ((h.lt_iff hj).2 _ (by omega))).ne'
        · rw [knotWeight, ite_eq_left (by simp)]
          exact prod_ne_zero_iff.2 fun k hk =>
            inv_ne_zero (sub_ne_zero.2 (h.ne hj k (Finset.ne_of_mem_erase hk)))
      · rcases lt_or_gt_of_ne hne with h' | h'
        · rw [ih i h' (Finset.mem_range.1 hi'), zero_mul]
        · simp only [w]
          rw [knotWeight, ite_eq_right (by simp only [Finset.mem_Icc]; omega), mul_zero, mul_zero]

/-! ### The knots of the program -/

/-- Interior knot `i = 1, 2, ...` of `SUVFE_KNOT` for cubic splines (`LVFE_FIX_ORDER = .TRUE.`), with
`points` points `P 1, P 2, ...` and `splines` splines. -/
noncomputable def interiorKnot (P : ℕ → ℝ) (points splines i : ℕ) : ℝ :=
  let inner : ℝ := splines - 4
  let stretch : ℝ := (points - 2 - inner) / 2
  let z : ℝ := (i + stretch) / (inner + 1 + 2 * stretch) * (points - 1) + 1
  let j := ⌊z⌋₊
  if P j = 0 then P (j + 1) else if P j = 1 then P (j - 1) else (1 - (z - j)) * P j + (z - j) * P (j + 1)

/-- The points of `n + 2` layers: the top, the full levels, the surface. -/
def columnPoint (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 1 then 0 else if i = n + 4 then 1 else x (i - 2)

variable {n : ℕ} {x : ℕ → ℝ}

/-- Interior knots of the input splines: `n + 4` points and as many splines. -/
noncomputable def inputKnots (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  interiorKnot (columnPoint n x) (n + 4) (n + 4) (j + 1)

/-- Interior knots of the output splines: one spline more, because of the condition at the top. -/
noncomputable def outputKnots (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  interiorKnot (columnPoint n x) (n + 4) (n + 5) (j + 1)

/-- The interior knots of the input splines are the full levels except the first and the last. -/
theorem inputKnots_eq (hx : IsLevels n x) {j : ℕ} (hj : j < n) :
    inputKnots n x j = x (j + 1) := by
  have hz : (((j + 1 : ℕ) : ℝ) + (((n + 4 : ℕ) : ℝ) - 2 - (((n + 4 : ℕ) : ℝ) - 4)) / 2)
      / (((n + 4 : ℕ) : ℝ) - 4 + 1 + 2 * ((((n + 4 : ℕ) : ℝ) - 2 - (((n + 4 : ℕ) : ℝ) - 4)) / 2))
        * (((n + 4 : ℕ) : ℝ) - 1) + 1 = ((j + 3 : ℕ) : ℝ) := by
    push_cast
    have : (n : ℝ) + 3 ≠ 0 := by positivity
    rw [show (n : ℝ) + 4 - 4 + 1 + 2 * ((n + 4 - 2 - (n + 4 - 4)) / 2) = n + 3 by ring]
    field_simp
    ring
  have hP : columnPoint n x (j + 3) = x (j + 1) := by
    rw [columnPoint, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  simp only [inputKnots, interiorKnot]
  rw [hz, Nat.floor_natCast, hP, ite_eq_right (hx.pos' (by omega)).ne',
    ite_eq_right (hx.lt_one' (by omega)).ne]
  ring

/-- Those of the output splines lie halfway between neighbouring full levels. -/
theorem outputKnots_eq (hx : IsLevels n x) {j : ℕ} (hj : j < n + 1) :
    outputKnots n x j = outputKnot x j := by
  have hz : (((j + 1 : ℕ) : ℝ) + (((n + 4 : ℕ) : ℝ) - 2 - (((n + 5 : ℕ) : ℝ) - 4)) / 2)
      / (((n + 5 : ℕ) : ℝ) - 4 + 1 + 2 * ((((n + 4 : ℕ) : ℝ) - 2 - (((n + 5 : ℕ) : ℝ) - 4)) / 2))
        * (((n + 4 : ℕ) : ℝ) - 1) + 1 = ((j + 2 : ℕ) : ℝ) + 1 / 2 := by
    push_cast
    have : (n : ℝ) + 3 ≠ 0 := by positivity
    rw [show (n : ℝ) + 5 - 4 + 1 + 2 * ((n + 4 - 2 - (n + 5 - 4)) / 2) = n + 3 by ring]
    field_simp
    ring
  have hf : ⌊((j + 2 : ℕ) : ℝ) + 1 / 2⌋₊ = j + 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have h1 : columnPoint n x (j + 2) = x j := by
    rw [columnPoint, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  have h2 : columnPoint n x (j + 2 + 1) = x (j + 1) := by
    rw [columnPoint, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  simp only [outputKnots, interiorKnot]
  rw [hz, hf, h1, h2, ite_eq_right (hx.pos' (by omega)).ne', ite_eq_right (hx.lt_one' (by omega)).ne,
    outputKnot]
  ring

/-! ### The same spaces, the same operator -/

/-- The input splines of the program. -/
noncomputable def inputSpline (n : ℕ) (x : ℕ → ℝ) (i : Fin (n + 4)) : ℝ → ℝ :=
  bspline n (inputKnots n x) 3 i

/-- The output splines of the program. `SUVFE_IMPLICITBC` sets the first one to zero and
the matrices leave it out; it is the only one that is not zero at the top. -/
noncomputable def outputSpline (n : ℕ) (x : ℕ → ℝ) (i : Fin (n + 4)) : ℝ → ℝ :=
  bspline (n + 1) (outputKnots n x) 3 (i + 1)

theorem IsLevels.isKnots_input (hx : IsLevels n x) :
    IsKnots n (inputKnots n x) where
  pos j hj := by rw [inputKnots_eq hx hj]; exact hx.pos' (by omega)
  lt_one j hj := by rw [inputKnots_eq hx hj]; exact hx.lt_one' (by omega)
  lt i j hij hj := by
    rw [inputKnots_eq hx hj, inputKnots_eq hx (hij.trans hj)]
    exact hx.lt _ _ (by omega) (by omega)

theorem IsLevels.isKnots_output (hx : IsLevels n x) :
    IsKnots (n + 1) (outputKnots n x) where
  pos j hj := by
    rw [outputKnots_eq hx hj, outputKnot]
    linarith [hx.pos' (i := j) (by omega), hx.pos' (i := j + 1) (by omega)]
  lt_one j hj := by
    rw [outputKnots_eq hx hj, outputKnot]
    linarith [hx.lt_one' (i := j) (by omega), hx.lt_one' (i := j + 1) (by omega)]
  lt i j hij hj := by
    rw [outputKnots_eq hx hj, outputKnots_eq hx (hij.trans hj), outputKnot, outputKnot]
    linarith [hx.lt i j hij (by omega), hx.lt (i + 1) (j + 1) (by omega) (by omega)]

/-- An independent family inside the span of a family of the same size spans the same space. -/
private theorem span_eq_of_mem {ι : Type*} [Fintype ι] {φ ψ : ι → ℝ → ℝ}
    (hi : LinearIndependent ℝ φ) (hm : ∀ i, φ i ∈ Submodule.span ℝ (Set.range ψ)) :
    Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := by
  have hle : Submodule.span ℝ (Set.range φ) ≤ Submodule.span ℝ (Set.range ψ) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hm i)
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  exact (Submodule.eq_of_le_of_finrank_le hle
    ((finrank_range_le_card ψ).trans_eq (finrank_span_eq_card hi).symm)).symm

/-- **The input splines of the program span the input space.** -/
theorem span_inputSpline (hx : IsLevels n x) :
    Submodule.span ℝ (Set.range (inputBasis n x)) = Submodule.span ℝ (Set.range (inputSpline n x)) := by
  have hk := hx.isKnots_input
  refine span_eq_of_mem (linearIndependent_of_combination fun c hc => ?_) fun i => ?_
  · refine eq_zero_of_coeff (bspline_independent hk fun s _ => ?_)
    refine Eq.trans ?_ (congrFun hc s)
    rw [combination, ← Fin.sum_univ_eq_sum_range (fun k => coeff c k * bspline n _ 3 k s)]
    exact sum_congr rfl fun i _ => by simp [coeff, inputSpline]
  · obtain ⟨c, hc, -, -⟩ := firstPiece_three hk
    have pow (k : ℕ) (h : k < 4) :
        (fun s => s ^ k) ∈ Submodule.span ℝ (Set.range (inputBasis n x)) :=
      Submodule.subset_span ⟨⟨k, by omega⟩, by simp [inputBasis, h]⟩
    have cube (j : ℕ) (h : j < n) :
        truncatedCube (x (j + 1)) ∈ Submodule.span ℝ (Set.range (inputBasis n x)) :=
      Submodule.subset_span ⟨⟨j + 4, by omega⟩, by simp [inputBasis]⟩
    have e : inputSpline n x i = ∑ k ∈ range 4, c i k • (fun s : ℝ => s ^ k)
        + ∑ j ∈ range n, ((knots n (inputKnots n x) (i + 3 + 1) - knots n (inputKnots n x) i)
          * knotWeight (knots n (inputKnots n x)) 3 i (j + 4)) • truncatedCube (x (j + 1)) := by
      funext s
      rw [inputSpline, bspline_eq hk, hc]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, truncatedPower_three]
      congr 1
      · simp [cub, sum_range_succ]
      · exact sum_congr rfl fun j hj => by rw [inputKnots_eq hx (Finset.mem_range.1 hj)]
    rw [e]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (pow k (Finset.mem_range.1 hk)))
      (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (cube j (Finset.mem_range.1 hj)))

/-- **The output splines of the program span the output space.** -/
theorem span_outputSpline (hx : IsLevels n x) :
    Submodule.span ℝ (Set.range (outputBasis n x))
      = Submodule.span ℝ (Set.range (outputSpline n x)) := by
  have hk := hx.isKnots_output
  refine span_eq_of_mem (linearIndependent_of_combination fun c hc => ?_) fun i => ?_
  · have hy := bspline_independent hk (y := fun k => if k = 0 then 0 else coeff c (k - 1))
      fun s _ => by
        refine (sum_range_succ' _ (n + 4)).trans (Eq.trans ?_ (congrFun hc s))
        rw [ite_eq_left rfl, zero_mul, add_zero, combination, ← Fin.sum_univ_eq_sum_range
          (fun k => (if k + 1 = 0 then 0 else coeff c (k + 1 - 1)) * bspline (n + 1) _ 3 (k + 1) s)]
        exact sum_congr rfl fun i _ => by simp [coeff, outputSpline]
    exact eq_zero_of_coeff fun k hk' => by simpa using hy (k + 1) (by omega)
  · obtain ⟨c, hc, hc0, -⟩ := firstPiece_three hk
    have pow (k : ℕ) (h : k < 3) :
        (fun s => s ^ (k + 1)) ∈ Submodule.span ℝ (Set.range (outputBasis n x)) :=
      Submodule.subset_span ⟨⟨k, by omega⟩, by simp [outputBasis, h]⟩
    have cube (j : ℕ) (h : j < n + 1) :
        truncatedCube (outputKnot x j) ∈ Submodule.span ℝ (Set.range (outputBasis n x)) :=
      Submodule.subset_span ⟨⟨j + 3, by omega⟩, by simp [outputBasis]⟩
    have e : outputSpline n x i = ∑ k ∈ range 3, c (i + 1) (k + 1) • (fun s : ℝ => s ^ (k + 1))
        + ∑ j ∈ range (n + 1), ((knots (n + 1) (outputKnots n x) (i + 1 + 3 + 1)
          - knots (n + 1) (outputKnots n x) (i + 1))
          * knotWeight (knots (n + 1) (outputKnots n x)) 3 (i + 1) (j + 4)) • truncatedCube (outputKnot x j) := by
      funext s
      rw [outputSpline, bspline_eq hk, hc, hc0 _ 0 (by omega)]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, truncatedPower_three]
      congr 1
      · simp [cub, sum_range_succ]
      · exact sum_congr rfl fun j hj => by rw [outputKnots_eq hx (Finset.mem_range.1 hj)]
    rw [e]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (pow k (Finset.mem_range.1 hk)))
      (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (cube j (Finset.mem_range.1 hj)))

/-- `RINTBF11` as the program builds it, in exact arithmetic. -/
noncomputable def programOperator (n : ℕ) (x : ℕ → ℝ) : Matrix (Fin (n + 3)) (Fin (n + 4)) ℝ :=
  operatorMatrix (layerData n x) (inputSpline n x) (outputSpline n x) (outputPoint n x)

/-- **The construction of the program gives `layerOperator`**, and both matrices that it inverts are
invertible. -/
theorem programOperator_eq (hx : IsLevels n x) :
    programOperator n x = layerOperator n x ∧
      IsUnit (fitMatrix (layerData n x) (inputSpline n x)).det ∧
      IsUnit (massMatrix (outputSpline n x)).det :=
  ⟨operatorMatrix_eq_layerOperator hx (span_inputSpline hx) (span_outputSpline hx),
    isUnit_fitMatrix_of_span_eq hx (span_inputSpline hx),
    isUnit_massMatrix_of_span_eq hx (span_outputSpline hx)⟩

end Bjerknes.Column

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The implicit solve of the cloud scheme

After the limiter (`CloudLimiter`), `CLOUDSC` solves one linear system per layer for the amounts of liquid, ice, rain,
snow and vapour at the end of the step (`arpifs/phys_ec/cloudsc.F90`, 5.2.2, CY48R1.1). Three things are implicit: the
fast exchanges between the kinds, falling out of the layer, and transport by convection. The system is `M x = y`, where
`y` is the amount before the step with the limited explicit exchanges and everything that comes in from outside.

* `cloudMatrix_colSum`, `cloudMatrix_budget`: **water is conserved**: what is there at the end and what has left the
  layer add up to the right-hand side.
* `solution_nonneg`: **if no kind is below zero on the right-hand side, none is in the solution.**
* `negPart_solution_le`: otherwise the solution has no more below zero in total than the right-hand side.
* `solution_unique`, `eliminate_solves`: **there is exactly one solution**, and the program's elimination, which never
  exchanges rows, finds it. `one_le_pivots`: no number that it divides by is below 1.
* `resetSmall_total`: the program then sets kinds below a small `ε` to zero and gives the rest to vapour. This keeps
  the total in the layer.
* `resetSmall_budget`, `resetSmall_gap_le`: **but not the budget**: what falls out is computed from the new amounts,
  while the solve has used the old ones. Resetting a small positive amount loses water, resetting a negative one creates
  it. The gap is at most `δ` times the sum of the rates of leaving, where `δ` is the larger of
  `ε` and the total below zero on the right-hand side.

All this needs only that the rates are not negative and, for `resetSmall_budget`, that vapour does not leave the layer.
We do not say that the rates are right: most are empirical. The statements are about exact arithmetic, one layer and one
step. Temperature is not considered.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- `ZQLHS`: the matrix of the implicit solve. The rates are per unit of what is there at the end of the step:
`B j k` is how much of kind `k` turns into kind `j`, `B j j` how much of `j` leaves with the convective mass flux, and
`fall j` how much falls out. They can be larger than 1. -/
def cloudMatrix (fall : ι → K) (B : ι → ι → K) (j k : ι) : K :=
  if j = k then 1 + fall j + ∑ o, B o j else -B j k

/-- **Every column of the matrix adds up to 1 plus what leaves the layer.** -/
theorem cloudMatrix_colSum (fall : ι → K) (B : ι → ι → K) (k : ι) :
    ∑ j, cloudMatrix fall B j k = 1 + fall k + B k k := by
  have : ∀ j, cloudMatrix fall B j k = -B j k + if j = k then 1 + fall k + ∑ o, B o k + B k k else 0 := fun j => by
    rcases eq_or_ne j k with rfl | h
    · simp [cloudMatrix]
    · simp [cloudMatrix, h]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_neg_distrib]
  ring

/-- **The budget of water**: what is there at the end, with what has left the layer, is what was there and what came
in. -/
theorem cloudMatrix_budget {fall : ι → K} {B : ι → ι → K} {x y : ι → K}
    (h : ∀ j, ∑ k, cloudMatrix fall B j k * x k = y j) : ∑ k, (1 + fall k + B k k) * x k = ∑ j, y j := by
  simp only [← h, ← cloudMatrix_colSum, sum_mul]
  exact sum_comm

end General

section Sign

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For a matrix without positive entries off the diagonal whose columns add up to at least 1, **the solution has no
more below zero in total than the right-hand side.** -/
theorem negPart_solution_le {M : ι → ι → K} (off : ∀ j k, j ≠ k → M j k ≤ 0) (col : ∀ k, 1 ≤ ∑ j, M j k)
    {x y : ι → K}
    (h : ∀ j, ∑ k, M j k * x k = y j) : ∑ j, max (-x j) 0 ≤ ∑ j, max (-y j) 0 := by
  classical
  have part : ∀ k, x k < 0 → 1 ≤ ∑ j with x j < 0, M j k := fun k hk => by
    have : ∑ j with ¬x j < 0, M j k ≤ 0 := sum_nonpos fun j hj => off j k fun e => (mem_filter.1 hj).2 (e ▸ hk)
    linarith [col k, sum_filter_add_sum_filter_not univ (fun j => x j < 0) fun j => M j k]
  have part' : ∀ k, ¬x k < 0 → ∑ j with x j < 0, M j k ≤ 0 := fun k hk =>
    sum_nonpos fun j hj => off j k fun e => hk (e ▸ (mem_filter.1 hj).2)
  calc ∑ j, max (-x j) 0 = ∑ k, if x k < 0 then -x k else 0 := sum_congr rfl fun k _ => by
        split_ifs with hk
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
    _ ≤ ∑ k, -((∑ j with x j < 0, M j k) * x k) := sum_le_sum fun k _ => by
        split_ifs with hk
        · nlinarith [part k hk]
        · nlinarith [part' k hk]
    _ = ∑ j with x j < 0, -y j := by
        simp only [← h, sum_mul, ← sum_neg_distrib]
        exact sum_comm
    _ ≤ ∑ j with x j < 0, max (-y j) 0 := sum_le_sum fun j _ => le_max_left _ _
    _ ≤ ∑ j, max (-y j) 0 := sum_le_univ_sum_of_nonneg fun j => le_max_right _ _

/-- **If nothing is below zero on the right-hand side, nothing is in the solution.** -/
theorem solution_nonneg {M : ι → ι → K} (off : ∀ j k, j ≠ k → M j k ≤ 0) (col : ∀ k, 1 ≤ ∑ j, M j k) {x y : ι → K}
    (h : ∀ j, ∑ k, M j k * x k = y j) (hy : ∀ j, 0 ≤ y j) (j : ι) : 0 ≤ x j := by
  have a := negPart_solution_le off col h
  rw [sum_eq_zero fun j _ => max_eq_right (neg_nonpos.2 (hy j))] at a
  have b := single_le_sum (f := fun j => max (-x j) 0) (fun j _ => le_max_right _ _) (mem_univ j)
  linarith [le_max_left (-x j) 0]

/-- **There is at most one solution.** -/
theorem solution_unique {M : ι → ι → K} (off : ∀ j k, j ≠ k → M j k ≤ 0) (col : ∀ k, 1 ≤ ∑ j, M j k) {x x' y : ι → K}
    (h : ∀ j, ∑ k, M j k * x k = y j) (h' : ∀ j, ∑ k, M j k * x' k = y j) : x = x' := by
  have d : ∀ {u v : ι → K}, (∀ j, ∑ k, M j k * u k = y j) → (∀ j, ∑ k, M j k * v k = y j) → ∀ j, 0 ≤ u j - v j :=
    fun hu hv => solution_nonneg off col (y := 0) (fun j => by simp [mul_sub, hu, hv]) fun _ => le_rfl
  funext j
  linarith [d h h' j, d h' h j]

theorem cloudMatrix_off [DecidableEq ι] {fall : ι → K} {B : ι → ι → K} (hB : ∀ j k, 0 ≤ B j k) (j k : ι) (h : j ≠ k) :
    cloudMatrix fall B j k ≤ 0 := by
  simpa [cloudMatrix, h] using hB j k

theorem one_le_cloudMatrix_colSum [DecidableEq ι] {fall : ι → K} {B : ι → ι → K} (hf : ∀ j, 0 ≤ fall j)
    (hB : ∀ j k, 0 ≤ B j k) (k : ι) : 1 ≤ ∑ j, cloudMatrix fall B j k := by
  rw [cloudMatrix_colSum]
  linarith [hf k, hB k k]

end Sign

section Elimination

variable {K : Type*} [Field K]

/-- What elimination leaves of a matrix after its first step: a multiple of the first row is subtracted from each of the
others. -/
def reduced {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → K) (j k : Fin n) : K :=
  M j.succ k.succ - M j.succ 0 / M 0 0 * M 0 k.succ

/-- The program's solver: elimination without exchange of rows, then back substitution. -/
def eliminate : (n : ℕ) → (Fin n → Fin n → K) → (Fin n → K) → Fin n → K
  | 0, _, _ => Fin.elim0
  | n + 1, M, y =>
    let x := eliminate n (reduced M) fun j => y j.succ - M j.succ 0 / M 0 0 * y 0
    Fin.cons ((y 0 - ∑ k, M 0 k.succ * x k) / M 0 0) x

/-- The numbers by which `eliminate` divides. -/
def pivots : (n : ℕ) → (Fin n → Fin n → K) → Fin n → K
  | 0, _ => Fin.elim0
  | n + 1, M => Fin.cons (M 0 0) (pivots n (reduced M))

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem one_le_first {n : ℕ} {M : Fin (n + 1) → Fin (n + 1) → K} (off : ∀ j k, j ≠ k → M j k ≤ 0)
    (col : ∀ k, 1 ≤ ∑ j, M j k) : 1 ≤ M 0 0 := by
  have c := col 0
  rw [Fin.sum_univ_succ] at c
  linarith [sum_nonpos fun (j : Fin n) (_ : j ∈ univ) => off _ _ (Fin.succ_ne_zero j)]

/-- What is left has the same two properties as the matrix. -/
theorem reduced_mem {n : ℕ} {M : Fin (n + 1) → Fin (n + 1) → K} (off : ∀ j k, j ≠ k → M j k ≤ 0)
    (col : ∀ k, 1 ≤ ∑ j, M j k) : (∀ j k, j ≠ k → reduced M j k ≤ 0) ∧ ∀ k, 1 ≤ ∑ j, reduced M j k := by
  have c : ∀ k, 1 ≤ M 0 k + ∑ j : Fin n, M j.succ k := fun k => by simpa [Fin.sum_univ_succ] using col k
  have p : 0 < M 0 0 := one_pos.trans_le (one_le_first off col)
  have u : ∀ k : Fin n, M 0 k.succ ≤ 0 := fun k => off _ _ (Fin.succ_ne_zero k).symm
  refine ⟨fun j k h => ?_, fun k => ?_⟩
  · have l : M j.succ 0 / M 0 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (off _ _ (Fin.succ_ne_zero j)) p.le
    have := off j.succ k.succ fun e => h (Fin.succ_injective _ e)
    rw [reduced]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos l (u k)]
  · simp only [reduced]
    rw [sum_sub_distrib, ← sum_mul, ← sum_div]
    have : -1 ≤ (∑ j : Fin n, M j.succ 0) / M 0 0 := by
      rw [le_div_iff₀ p]
      linarith [c 0]
    nlinarith [c k.succ, u k]

/-- **The elimination never divides by a number below 1.** -/
theorem one_le_pivots {n : ℕ} {M : Fin n → Fin n → K} (off : ∀ j k, j ≠ k → M j k ≤ 0)
    (col : ∀ k, 1 ≤ ∑ j, M j k) (j : Fin n) : 1 ≤ pivots n M j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have r := reduced_mem off col
    exact Fin.cases (one_le_first off col) (fun j => ih r.1 r.2 j) j

/-- **The elimination solves the system**, for every matrix of this kind. -/
theorem eliminate_solves {n : ℕ} {M : Fin n → Fin n → K} (off : ∀ j k, j ≠ k → M j k ≤ 0)
    (col : ∀ k, 1 ≤ ∑ j, M j k) (y : Fin n → K) (j : Fin n) : ∑ k, M j k * eliminate n M y k = y j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have p : 0 < M 0 0 := one_pos.trans_le (one_le_first off col)
    have r := reduced_mem off col
    have ih := ih r.1 r.2 fun j => y j.succ - M j.succ 0 / M 0 0 * y 0
    rw [eliminate]
    generalize eliminate (K := K) n _ _ = x at ih ⊢
    have first : M 0 0 * ((y 0 - ∑ k, M 0 k.succ * x k) / M 0 0) + ∑ k, M 0 k.succ * x k = y 0 := by
      field_simp
      ring
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases first (fun j => ?_) j
    have e := ih j
    simp only [reduced, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at e
    have : M j.succ 0 * ((y 0 - ∑ k, M 0 k.succ * x k) / M 0 0)
        = M j.succ 0 / M 0 0 * y 0 - M j.succ 0 / M 0 0 * ∑ k, M 0 k.succ * x k := by ring
    rw [this]
    linarith

end Elimination

section Reset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [LinearOrder K]

/-- What the program does after the solve: kinds below `ε` are set to zero, and what was there, positive or negative,
goes to vapour, here `v`. -/
def resetSmall (ε : K) (v : ι) (x : ι → K) (j : ι) : K :=
  if j = v then x v + ∑ k with k ≠ v ∧ x k < ε, x k else if x j < ε then 0 else x j

/-- This keeps the total. -/
theorem resetSmall_total (ε : K) (v : ι) (x : ι → K) : ∑ j, resetSmall ε v x j = ∑ j, x j := by
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ x (mem_univ v), resetSmall, ite_eq_left rfl, add_assoc]
  congr 1
  rw [sum_filter, ← add_sum_erase _ _ (mem_univ v)]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [resetSmall, ne_of_mem_erase hj, not_false_eq_true, true_and, ite_false]
  split_ifs <;> simp

/-- **The budget after the reset.** What leaves the layer is computed from the reset amounts, while the solve has used
the amounts before. So the budget misses what would have left of the kinds that were reset. -/
theorem resetSmall_budget {fall : ι → K} {B : ι → ι → K} {x y : ι → K} {v : ι} (hv : fall v + B v v = 0) (ε : K)
    (h : ∀ j, ∑ k, cloudMatrix fall B j k * x k = y j) :
    ∑ j, resetSmall ε v x j + ∑ j, (fall j + B j j) * resetSmall ε v x j
      = ∑ j, y j - ∑ j with j ≠ v ∧ x j < ε, (fall j + B j j) * x j := by
  have a := cloudMatrix_budget h
  simp only [add_assoc, add_mul (1 : K), one_mul, sum_add_distrib] at a
  rw [resetSmall_total, ← a, sum_filter, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j v with rfl | n
  · simp [hv]
  · simp only [resetSmall, n, ne_eq, not_false_eq_true, true_and, ite_false]
    split_ifs <;> simp

variable [IsStrictOrderedRing K]

/-- **The gap is small**: if the right-hand side has at most `δ` below zero in total, and `ε ≤ δ`, it is at most `δ`
times the sum of the rates of leaving. -/
theorem resetSmall_gap_le {fall : ι → K} {B : ι → ι → K} {x y : ι → K} {v : ι} {ε δ : K} (hf : ∀ j, 0 ≤ fall j)
    (hB : ∀ j k, 0 ≤ B j k) (h : ∀ j, ∑ k, cloudMatrix fall B j k * x k = y j) (hy : ∑ j, max (-y j) 0 ≤ δ)
    (hε : ε ≤ δ) :
    |∑ j with j ≠ v ∧ x j < ε, (fall j + B j j) * x j| ≤ δ * ∑ j, (fall j + B j j) := by
  have n := (negPart_solution_le (cloudMatrix_off hB) (one_le_cloudMatrix_colSum hf hB) h).trans hy
  have c : ∀ j, 0 ≤ fall j + B j j := fun j => add_nonneg (hf j) (hB j j)
  have b : ∀ j, x j < ε → |x j| ≤ δ := fun j hj => by
    have := single_le_sum (f := fun j => max (-x j) 0) (fun j _ => le_max_right _ _) (mem_univ j)
    exact abs_le.2 ⟨by linarith [le_max_left (-x j) 0], by linarith⟩
  rw [mul_sum]
  calc _ ≤ ∑ j with j ≠ v ∧ x j < ε, |(fall j + B j j) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j with j ≠ v ∧ x j < ε, δ * (fall j + B j j) := sum_le_sum fun j hj => by
        rw [abs_mul, abs_of_nonneg (c j), mul_comm]
        exact mul_le_mul_of_nonneg_right (b j (mem_filter.1 hj).2.2) (c j)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun j =>
        mul_nonneg ((sum_nonneg fun _ _ => le_max_right _ _).trans hy) (c j)

end Reset

end Bjerknes.Physics

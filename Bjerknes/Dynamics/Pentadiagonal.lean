module

public import Bjerknes.Dynamics.ImplicitCoriolis

/-!
# The pentadiagonal solver

After the vorticity is removed, the divergence of wavenumber `n` is coupled with that of `n - 2` and
`n + 2`. In one vertical mode, with eigenvalue `l` of the vertical matrix, the even and the odd `n` form two
separate tridiagonal systems. `SIMPLICO` (`algor/external/linalg/simplico.F90`, CY48R1.1) solves each of them by
elimination from small to large `n`, without exchanging rows, and then goes back.

* `elimination_solves`: this solves any tridiagonal system whose pivots are not zero.
* `elimination_unique`: and no other vector does.
* `elimination_nonneg`: a right-hand side that is not negative gives a solution that is not negative, if the signs are
  those of a diffusion.
* `one_le_re_pivot`: if the eigenvalue is not negative, every pivot has real part at least 1. So, in
  exact arithmetic, the program never divides by zero.
* `simplico_solves`: the result satisfies the coupled equations of this mode.

For `m = 0` the program starts the even chain at `n = 0`, where the divergence is zero. The coefficient that
couples it to `n = 2` is then multiplied by zero, so starting at `n = 2` gives the same. The pivot at
`n = 0` is 1. For `m = 0` the program also sets the imaginary parts to zero. They are zero for a real field,
and the definition here does not do this.
-/

@[expose] public section

namespace Bjerknes.Dynamics

open Finset Complex

section Elimination

variable {K : Type*} [Field K] (sub diag sup y : ℕ → K)

/-- Pivot of row `j` in the elimination (`ZGAMMA + i ZDELTA`). -/
def pivot : ℕ → K
  | 0 => diag 0
  | j + 1 => diag (j + 1) - sub (j + 1) * sup j / pivot j

/-- Right-hand side after the forward sweep, divided by the pivot. The program stores minus this. -/
def forward : ℕ → K
  | 0 => y 0 / pivot sub diag sup 0
  | j + 1 => (y (j + 1) - sub (j + 1) * forward j) / pivot sub diag sup (j + 1)

/-- The backward sweep, counted from the last row `L`. -/
def backward (L : ℕ) : ℕ → K
  | 0 => forward sub diag sup y L
  | i + 1 => forward sub diag sup y (L - (i + 1))
      - sup (L - (i + 1)) / pivot sub diag sup (L - (i + 1)) * backward L i

/-- Solution of the system with rows `0, ..., L` by elimination. -/
def elimination (L j : ℕ) : K := backward sub diag sup y L (L - j)

/-- Row `j` of the tridiagonal system. -/
def IsRow (L : ℕ) (x : ℕ → K) (j : ℕ) : Prop :=
  (if 0 < j then sub j * x (j - 1) else 0) + diag j * x j + (if j < L then sup j * x (j + 1) else 0)
    = y j

variable {sub diag sup y} {L : ℕ}

theorem elimination_last : elimination sub diag sup y L L = forward sub diag sup y L := by
  simp [elimination, backward]

theorem elimination_of_lt {j : ℕ} (hj : j < L) : elimination sub diag sup y L j
    = forward sub diag sup y j
      - sup j / pivot sub diag sup j * elimination sub diag sup y L (j + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, L - j = i + 1 := ⟨L - j - 1, by omega⟩
  have h₁ : L - (i + 1) = j := by omega
  have h₂ : L - (j + 1) = i := by omega
  rw [elimination, elimination, hi, h₂, backward, h₁]

/-- A vector solves the system exactly when it satisfies the rows of the backward sweep. -/
theorem isRow_iff (h : ∀ j ≤ L, pivot sub diag sup j ≠ 0) (x : ℕ → K) :
    (∀ j ≤ L, IsRow sub diag sup y L x j) ↔
      ∀ j ≤ L, x j = forward sub diag sup y j
        - if j < L then sup j / pivot sub diag sup j * x (j + 1) else 0 := by
  -- Row `j` after elimination, given the eliminated row above it.
  have step {j : ℕ} (hj : j ≤ L) (above : ∀ i, j = i + 1 → x i = forward sub diag sup y i
      - if i < L then sup i / pivot sub diag sup i * x (i + 1) else 0) :
      IsRow sub diag sup y L x j ↔ x j = forward sub diag sup y j
        - if j < L then sup j / pivot sub diag sup j * x (j + 1) else 0 := by
    have hp := h j hj
    rw [IsRow]
    rcases j with - | i
    · rw [pivot] at hp
      simp only [lt_self_iff_false, ite_false, zero_add, forward, pivot]
      split_ifs
      · rw [← mul_right_inj' hp (b := x 0)]
        field_simp
        rw [eq_sub_iff_add_eq]
      · rw [← mul_right_inj' hp (b := x 0)]
        field_simp
        simp
    · have hi := h i (by omega)
      have hx := above i rfl
      rw [ite_eq_left (by omega)] at hx
      have hd : diag (i + 1)
          = pivot sub diag sup (i + 1) + sub (i + 1) * (sup i / pivot sub diag sup i) := by
        rw [pivot]
        ring
      simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, forward]
      rw [hx, hd, ← mul_right_inj' hp (b := x (i + 1))]
      generalize sup i / pivot sub diag sup i = w
      generalize pivot sub diag sup (i + 1) = q at hp ⊢
      have cancel (s : K) : q * ((y (i + 1) - sub (i + 1) * forward sub diag sup y i) / q - s)
          = y (i + 1) - sub (i + 1) * forward sub diag sup y i - q * s := by
        rw [mul_sub, mul_div_cancel₀ _ hp]
      rw [cancel, mul_ite, mul_zero, ← mul_assoc, mul_div_cancel₀ _ hp]
      constructor <;> intro e <;> linear_combination e
  constructor
  · intro hx j
    induction j with
    | zero => exact fun hj => (step hj (by simp)).1 (hx 0 hj)
    | succ i ih =>
      intro hj
      refine (step hj fun i' e => ?_).1 (hx _ hj)
      obtain rfl : i = i' := by omega
      exact ih (by omega)
  · intro hx j hj
    exact (step hj fun i e => hx i (by omega)).2 (hx j hj)

/-- **Elimination solves the system** if no pivot is zero. -/
theorem elimination_solves (h : ∀ j ≤ L, pivot sub diag sup j ≠ 0) {j : ℕ} (hj : j ≤ L) :
    IsRow sub diag sup y L (elimination sub diag sup y L) j := by
  refine (isRow_iff h _).2 (fun j hj => ?_) j hj
  split_ifs with hl
  · exact elimination_of_lt hl
  · obtain rfl : j = L := by omega
    rw [elimination_last, sub_zero]

/-- No other vector solves it. -/
theorem elimination_unique (h : ∀ j ≤ L, pivot sub diag sup j ≠ 0) {x : ℕ → K}
    (hx : ∀ j ≤ L, IsRow sub diag sup y L x j) {j : ℕ} (hj : j ≤ L) :
    x j = elimination sub diag sup y L j := by
  have h₁ := (isRow_iff h x).1 hx
  induction hk : L - j generalizing j with
  | zero =>
    obtain rfl : j = L := by omega
    rw [h₁ j hj, elimination_last]
    simp
  | succ k ih =>
    have hl : j < L := by omega
    rw [h₁ j hj, elimination_of_lt hl, ite_eq_left hl, ih (by omega) (by omega)]

/-- **If the pivots are positive and no number beside the diagonal is, a right-hand side that is not negative gives a
solution that is not negative.** -/
theorem elimination_nonneg [LinearOrder K] [IsStrictOrderedRing K] (h : ∀ j ≤ L, 0 < pivot sub diag sup j)
    (hsub : ∀ j ≤ L, sub j ≤ 0) (hsup : ∀ j ≤ L, sup j ≤ 0) (hy : ∀ j ≤ L, 0 ≤ y j) {j : ℕ} (hj : j ≤ L) :
    0 ≤ elimination sub diag sup y L j := by
  have hf : ∀ j ≤ L, 0 ≤ forward sub diag sup y j := by
    intro j
    induction j with
    | zero => exact fun hj => div_nonneg (hy 0 hj) (h 0 hj).le
    | succ j ih =>
      intro hj
      have := mul_nonneg (neg_nonneg.2 (hsub _ hj)) (ih (by omega))
      exact div_nonneg (by linarith [hy _ hj]) (h _ hj).le
  induction hk : L - j generalizing j with
  | zero =>
    obtain rfl : j = L := by omega
    rw [elimination_last]
    exact hf j hj
  | succ k ih =>
    have := mul_nonneg (div_nonneg (neg_nonneg.2 (hsup j hj)) (h j hj).le)
      (ih (show j + 1 ≤ L by omega) (by omega))
    rw [elimination_of_lt (by omega)]
    rw [neg_div] at this
    linarith [hf j hj]

end Elimination

section Chains

variable {K : Type*} [Field K] (a N : ℕ) (rot minus plus cl : ℕ → K)

/-- Coefficient of `D n` after the vorticity is removed. `cl n` is `ZBDT2 * RLAPDI(n)` times the eigenvalue. -/
def chainDiag (n : ℕ) : K :=
  rot n - cl n + (if a < n then minus n * plus (n - 1) / rot (n - 1) else 0)
    + if n < N then plus n * minus (n + 1) / rot (n + 1) else 0

/-- Coefficient of `D (n + 2)` (`ZSUPR + i ZSUPI`). -/
def chainSup (n : ℕ) : K := plus n * plus (n + 1) / rot (n + 1)

/-- Coefficient of `D (n - 2)` (`ZSUBR + i ZSUBI`). -/
def chainSub (n : ℕ) : K := minus (n - 1) * minus n / rot (n - 1)

/-- Elimination for the chain `b, b + 2, ...` that contains `n`, where `b` is `a` or `a + 1`. -/
def solveChains (y : ℕ → K) (n : ℕ) : K :=
  let b := a + (n - a) % 2
  elimination (fun j => chainSub rot minus (b + 2 * j))
    (fun j => chainDiag a N rot minus plus cl (b + 2 * j))
    (fun j => chainSup rot plus (b + 2 * j)) (fun j => y (b + 2 * j)) ((N - b) / 2) ((n - b) / 2)

end Chains

section Coriolis

/-- `chainDiag` for an eigenvalue `l` and `c = ZBDT2 * RLAPDI`. -/
noncomputable def modeDiag (f : ℝ) (m N : ℕ) (c : ℕ → ℝ) (l : ℝ) (n : ℕ) : ℂ :=
  chainDiag (max m 1) N (rotation f m) (fun n => (coriolisMinus f m n : ℂ))
    (fun n => (coriolisPlus f m n : ℂ)) (fun n => c n * l) n

/-- `chainSup` for the coefficients of OpenIFS. -/
noncomputable def modeSup (f : ℝ) (m n : ℕ) : ℂ :=
  chainSup (rotation f m) (fun n => (coriolisPlus f m n : ℂ)) n

/-- `chainSub` for the coefficients of OpenIFS. -/
noncomputable def modeSub (f : ℝ) (m n : ℕ) : ℂ :=
  chainSub (rotation f m) (fun n => (coriolisMinus f m n : ℂ)) n

variable {f : ℝ} {m N : ℕ} {c : ℕ → ℝ} {l : ℝ}

theorem coupling_coupling (x : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) :
    rotation f m n * x n + coupling f m N (fun j => coupling f m N x j / rotation f m j) n
        - c n * (l * x n)
      = (if max m 1 + 1 < n then modeSub f m n * x (n - 2) else 0) + modeDiag f m N c l n * x n
        + if n + 1 < N then modeSup f m n * x (n + 2) else 0 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hn
  have e₁ (h : max m 1 < n) : n - 1 + 1 = n := by omega
  have e₂ : n - 1 - 1 = n - 2 := by omega
  have e₃ (h : max m 1 < n) : n - 1 < N := by omega
  have e₄ : max m 1 < n + 1 := by omega
  have e₅ : max m 1 < n - 1 ↔ max m 1 + 1 < n := by omega
  simp only [coupling, couple, modeDiag, modeSub, modeSup, chainDiag, chainSub, chainSup, e₂, e₄, e₅,
    ite_true, Nat.add_sub_cancel]
  by_cases a : max m 1 < n <;> by_cases b : n < N <;> by_cases u : max m 1 + 1 < n <;>
    by_cases v : n + 1 < N <;> try omega
  all_goals simp only [a, b, u, v, ite_true, ite_false, e₁, e₃]
  all_goals ring

theorem re_div_nonneg {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ ((u : ℂ) / z).re := by
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg hu hz) (normSq_nonneg z)

theorem coriolisPlus_mul_minus_nonneg (f : ℝ) (m n : ℕ) :
    0 ≤ coriolisPlus f m n * coriolisMinus f m (n + 1) := by
  have : coriolisPlus f m n * coriolisMinus f m (n + 1)
      = (f * Spectral.epsilon m (n + 1)) ^ 2 * (n * (n + 2) / (n + 1) ^ 2) := by
    simp only [coriolisPlus, coriolisMinus, plusOf, minusOf]
    push_cast
    field_simp
    ring
  rw [this]
  positivity

/-- **No pivot is zero**: every pivot has real part at least 1. `a` is the first wavenumber of the chain.
What is left after the contribution of the vorticity of `n + 1` is taken out is the pivot of the
elimination for the original equations, with vorticity and divergence in turn. -/
theorem one_le_re_pivot (hl : ∀ n, c n * l ≤ 0) {a : ℕ} (ha : max m 1 ≤ a) :
    ∀ j, a + 2 * j ≤ N → 1 ≤ (pivot (fun j => modeSub f m (a + 2 * j))
      (fun j => modeDiag f m N c l (a + 2 * j)) (fun j => modeSup f m (a + 2 * j)) j).re := by
  let w (n : ℕ) : ℝ := coriolisPlus f m n * coriolisMinus f m (n + 1)
  have hw (n : ℕ) : 0 ≤ w n := coriolisPlus_mul_minus_nonneg f m n
  have hr (n : ℕ) : 0 ≤ (rotation f m n).re := by simp [rotation_re]
  have own (n : ℕ) : 1 ≤ (rotation f m n - c n * l).re := by
    have := hl n
    rw [sub_re, rotation_re, ← ofReal_mul, ofReal_re]
    linarith
  -- The contribution of the next vorticity has a real part that is not negative.
  have next (n : ℕ) : 0 ≤ (if n < N then (w n : ℂ) / rotation f m (n + 1) else 0).re := by
    split_ifs
    · exact re_div_nonneg (hw n) (hr _)
    · simp
  have key (j : ℕ) (hj : a + 2 * j ≤ N) : ∃ q : ℂ, 1 ≤ q.re ∧
      pivot (fun j => modeSub f m (a + 2 * j)) (fun j => modeDiag f m N c l (a + 2 * j))
        (fun j => modeSup f m (a + 2 * j)) j
      = q + if a + 2 * j < N then (w (a + 2 * j) : ℂ) / rotation f m (a + 2 * j + 1) else 0 := by
    induction j with
    | zero =>
      refine ⟨_, ?_, by rw [pivot, modeDiag, chainDiag]; push_cast [w]; rfl⟩
      rw [add_re]
      refine le_add_of_le_of_nonneg (own _) ?_
      split_ifs with h
      · have := re_div_nonneg (hw (a - 1)) (hr (a - 1))
        rw [show w (a - 1) = coriolisMinus f m a * coriolisPlus f m (a - 1) by
          rw [mul_comm]
          simp only [w, Nat.sub_add_cancel (by omega : 1 ≤ a)]] at this
        simpa using this
      · simp
    | succ j ih =>
      obtain ⟨q, hq, e⟩ := ih (by omega)
      set n := a + 2 * j with hn
      have hn' : a + 2 * (j + 1) = n + 2 := by omega
      rw [hn'] at hj ⊢
      have hN : n < N := by omega
      rw [ite_eq_left hN] at e
      have hr₁ := rotation_ne_zero f m (n + 1)
      have hq₀ : q ≠ 0 := fun h => by norm_num [h] at hq
      have hp : q + (w n : ℂ) / rotation f m (n + 1) ≠ 0 := fun h => by
        have := add_re q ((w n : ℂ) / rotation f m (n + 1))
        rw [h, zero_re] at this
        have := re_div_nonneg (hw n) (hr (n + 1))
        linarith
      have hp' : q * rotation f m (n + 1) + w n ≠ 0 := fun h => hp <| by
        rw [← mul_div_cancel_right₀ q hr₁, ← add_div, h, zero_div]
      refine ⟨rotation f m (n + 2) - c (n + 2) * l
        + (w (n + 1) : ℂ) / (rotation f m (n + 1) + (w n : ℂ) / q), ?_, ?_⟩
      · rw [add_re]
        refine le_add_of_le_of_nonneg (own _) (re_div_nonneg (hw _) ?_)
        rw [add_re]
        exact add_nonneg (hr _) (re_div_nonneg (hw n) (by linarith))
      · rw [pivot, ← hn, e, hn']
        have hlow : max m 1 < n + 2 := by omega
        have product : modeSub f m (n + 2) * modeSup f m n
            = w n * w (n + 1) / rotation f m (n + 1) ^ 2 := by
          simp only [modeSub, modeSup, chainSub, chainSup, w, show n + 2 - 1 = n + 1 by omega]
          push_cast
          field_simp
        have inner : (w (n + 1) : ℂ) / (rotation f m (n + 1) + (w n : ℂ) / q)
            = w (n + 1) / rotation f m (n + 1)
              - w n * w (n + 1) / rotation f m (n + 1) ^ 2 / (q + w n / rotation f m (n + 1)) := by
          have : rotation f m (n + 1) * q + w n ≠ 0 := by rwa [mul_comm]
          field_simp
          ring
        have swap : (coriolisMinus f m (n + 2) : ℂ) * coriolisPlus f m (n + 1) = w (n + 1) := by
          simp only [w]
          push_cast
          ring
        rw [product, modeDiag, chainDiag, ite_eq_left hlow, show n + 2 - 1 = n + 1 by omega, swap, inner]
        push_cast [w]
        ring
  intro j hj
  obtain ⟨q, hq, e⟩ := key j hj
  rw [e, add_re]
  exact le_add_of_le_of_nonneg hq (next _)

/-- `SIMPLICO` for one vertical mode: elimination for the chain `a, a + 2, ...` that contains `n`. -/
noncomputable def simplico (f : ℝ) (m N : ℕ) (c : ℕ → ℝ) (l : ℝ) (y : ℕ → ℂ) (n : ℕ) : ℂ :=
  solveChains (max m 1) N (rotation f m) (fun n => (coriolisMinus f m n : ℂ))
    (fun n => (coriolisPlus f m n : ℂ)) (fun n => c n * l) y n

/-- **`SIMPLICO` solves the equations of one vertical mode** with eigenvalue `l`. -/
theorem simplico_solves (hl : ∀ n, c n * l ≤ 0) (y : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) :
    rotation f m n * simplico f m N c l y n
      + coupling f m N (fun j => coupling f m N (simplico f m N c l y) j / rotation f m j) n
      - c n * (l * simplico f m N c l y n) = y n := by
  rw [coupling_coupling _ hn]
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hn
  obtain ⟨a, ha⟩ : ∃ a, a = max m 1 + (n - max m 1) % 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, n = a + 2 * j := ⟨(n - max m 1) / 2, by omega⟩
  have value (k : ℕ) (hk : max m 1 ≤ k) (i : ℕ) (e : k = a + 2 * i) : simplico f m N c l y k
      = elimination (fun j => modeSub f m (a + 2 * j)) (fun j => modeDiag f m N c l (a + 2 * j))
        (fun j => modeSup f m (a + 2 * j)) (fun j => y (a + 2 * j)) ((N - a) / 2) i := by
    have h : max m 1 + (k - max m 1) % 2 = a := by omega
    have h' : (k - a) / 2 = i := by omega
    simp only [simplico, solveChains, h, h']
    rfl
  have row := elimination_solves (y := fun j => y (a + 2 * j)) (L := (N - a) / 2) (fun i hi h => by
    have := one_le_re_pivot (f := f) hl (by omega : max m 1 ≤ a) i (by omega : a + 2 * i ≤ N)
    rw [h] at this
    norm_num at this) (by omega : j ≤ (N - a) / 2)
  rw [IsRow] at row
  have b₁ : 0 < j ↔ max m 1 + 1 < n := by omega
  have b₂ : j < (N - a) / 2 ↔ n + 1 < N := by omega
  simp only [b₁, b₂, ← hj] at row
  rw [← row, value n h₁ j hj]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · split_ifs with h
    · rw [value (n - 2) (by omega) (j - 1) (by omega)]
    · rfl
  · split_ifs with h
    · rw [value (n + 2) (by omega) (j + 1) (by omega)]
    · rfl

end Coriolis

end Bjerknes.Dynamics

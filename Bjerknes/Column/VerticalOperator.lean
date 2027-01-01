module

public import Bjerknes.Column.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The column with an integral operator

On its default branch (`LVERTFE = .TRUE.`) OpenIFS replaces sums over layers by a matrix `M` that
integrates over the vertical coordinate `eta` (`RINTBF11`, applied by `VERDISINT`). This file
defines the routines that use it and decides when they convert energy exactly.

* `energy_conversion_iff`: exactly when `M` satisfies a discrete integration by parts.
* `operator_energy_identity_iff`: when the stored-energy identity holds.
* `energy_conversion_error`: what is left over for any `M`.
* `layerBelow_adjoint`: why the layer sums of version 1 convert energy exactly.

`M` is arbitrary here. Whether the matrix of OpenIFS satisfies the condition is a separate question.

## Conventions

Layers are numbered from 0, as in `Bjerknes.Column.Defs`. Row `k < n` of `M` integrates from the
top to the middle of layer `k`; row `n` integrates over the whole column (`KFLEV + 1` in Fortran).
Columns `0` and `KFLEV + 1` of the Fortran matrix multiply zeros and are left out.
`r i` is `VFE_RDETAH`, one over the thickness of layer `i` in `eta`.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Integral from the top down to level `k` (`VERDISINT` with `ITOP`, `11`). -/
def integralAbove {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (x : ℕ → K) (k : ℕ) : K :=
  ∑ j ∈ range n, M k j * x j

/-- Integral from level `k` down to the surface. `VERDISINT` with `IBOT` returns minus this. -/
def integralBelow {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (x : ℕ → K) (k : ℕ) : K :=
  integralAbove n M x n - integralAbove n M x k

/-- Geopotential of layer `k` (`PHIF` in `GPGEO`, finite-element branch). `δ` is `PLNPR`, which is
`DELP / PRESF` on this branch. The gas constant is the same in every layer; in moist air `T` is the
virtual temperature. At half levels (`PHI`) this branch uses the sum `halfGeopotential`. -/
def operatorGeopotential {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (R phis : K) (r T δ : ℕ → K)
    (k : ℕ) : K :=
  phis + integralBelow n M (fun j => R * T j * δ j * r j) k

/-- Discrete integration by parts. In the continuous case, for all `x` and `y`,
`(∫ x) (∫ y) = ∫ x(s) (∫ y above s) ds + ∫ y(s) (∫ x above s) ds`. -/
def IntegratesByParts (n : ℕ) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ k < n, ∀ j < n, M n k * M n j = M n k * M k j + M n j * M j k

/-- What is left over in the energy conversion, for any operator. -/
theorem sum_mul_integralBelow_sub (n : ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    ∑ k ∈ range n, M n k * y k * integralBelow n M x k
        - ∑ j ∈ range n, M n j * x j * integralAbove n M y j
      = ∑ k ∈ range n, ∑ j ∈ range n,
          (M n k * M n j - M n k * M k j - M n j * M j k) * (y k * x j) := by
  have h : ∑ j ∈ range n, M n j * x j * integralAbove n M y j
      = ∑ k ∈ range n, ∑ j ∈ range n, M n j * M j k * (y k * x j) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [integralAbove, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [integralBelow, integralAbove, integralAbove, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- A double sum against all products of two functions vanishes only if every entry does. -/
private theorem entries_eq_zero {n : ℕ} {c : ℕ → ℕ → ℝ}
    (h : ∀ x y : ℕ → ℝ, ∑ k ∈ range n, ∑ j ∈ range n, c k j * (y k * x j) = 0) :
    ∀ k < n, ∀ j < n, c k j = 0 := by
  intro k hk j hj
  simpa [Pi.single_apply, hk, hj] using h (Pi.single j 1) (Pi.single k 1)

/-- Energy conversion with the left-over written out. `D k` is the mass divergence of layer `k`
(`DIVDP` in `GPCTY`) and `integralAbove n M (D * r)` is `PSDIV`. -/
theorem energy_conversion_error (n : ℕ) (M : ℕ → ℕ → ℝ) (R phis : ℝ) (r T δ D : ℕ → ℝ) :
    ∑ k ∈ range n, M n k * (D k * r k) * operatorGeopotential n M R phis r T δ k
      = phis * integralAbove n M (fun k => D k * r k) n
        + ∑ j ∈ range n, M n j * (R * T j * δ j * r j) * integralAbove n M (fun k => D k * r k) j
        + ∑ k ∈ range n, ∑ j ∈ range n, (M n k * M n j - M n k * M k j - M n j * M j k)
            * (D k * r k * (R * T j * δ j * r j)) := by
  rw [← sum_mul_integralBelow_sub n M (fun j => R * T j * δ j * r j) fun k => D k * r k]
  simp only [operatorGeopotential, mul_add, sum_add_distrib]
  rw [integralAbove, mul_sum, add_add_sub_cancel]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- **Energy conversion with an integral operator.** It is exact for every temperature and every
divergence if and only if the operator integrates by parts. This is the counterpart of
`sum_layerGeopotential_mul`, which needs no condition. -/
theorem energy_conversion_iff {n : ℕ} {M : ℕ → ℕ → ℝ} {R phis : ℝ} {r δ : ℕ → ℝ} (hR : R ≠ 0)
    (hr : ∀ i < n, r i ≠ 0) (hδ : ∀ i < n, δ i ≠ 0) :
    (∀ T D : ℕ → ℝ,
      ∑ k ∈ range n, M n k * (D k * r k) * operatorGeopotential n M R phis r T δ k
        = phis * integralAbove n M (fun k => D k * r k) n
          + ∑ j ∈ range n, M n j * (R * T j * δ j * r j)
              * integralAbove n M (fun k => D k * r k) j)
      ↔ IntegratesByParts n M := by
  simp only [energy_conversion_error, add_eq_left]
  constructor
  · intro h k hk j hj
    have h0 := entries_eq_zero (n := n)
      (c := fun k j => M n k * M n j - M n k * M k j - M n j * M j k) (fun x y => by
        rw [← h (fun j => x j / (R * δ j * r j)) fun k => y k / r k]
        refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
        have := hr k (mem_range.1 hk)
        have := hr j (mem_range.1 hj)
        have := hδ j (mem_range.1 hj)
        field_simp) k hk j hj
    linarith
  · intro h T D
    refine sum_eq_zero fun k hk => sum_eq_zero fun j hj => ?_
    rw [h k (mem_range.1 hk) j (mem_range.1 hj)]
    ring

/-- **Column energy identity with an integral operator.** `dp` is `DELP` and `p` is the full-level
pressure, so `δ = dp / p`. The stored-energy identity holds for every temperature if and only if
the adjoint of `integralBelow`, applied to `dp`, gives the pressure `p`. -/
theorem operator_energy_identity_iff {n : ℕ} {M : ℕ → ℕ → ℝ} {R phis ps : ℝ} {r p dp : ℕ → ℝ}
    (hR : R ≠ 0) (hr : ∀ i < n, r i ≠ 0) (hp : ∀ i < n, p i ≠ 0) (hdp : ∀ i < n, dp i ≠ 0)
    (hps : integralAbove n M (fun k => dp k * r k) n = ps) :
    (∀ T : ℕ → ℝ,
      ∑ k ∈ range n, M n k * (dp k * r k)
          * operatorGeopotential n M R phis r T (fun i => dp i / p i) k
        = phis * ps + ∑ j ∈ range n, M n j * (dp j * r j) * (R * T j))
      ↔ ∀ j < n, ∑ k ∈ range n, M n k * (dp k * r k) * (M n j - M k j) = M n j * p j := by
  have key : ∀ T : ℕ → ℝ,
      ∑ k ∈ range n, M n k * (dp k * r k)
          * operatorGeopotential n M R phis r T (fun i => dp i / p i) k
        = phis * ps + ∑ j ∈ range n, R * T j * (dp j / p j) * r j
            * ∑ k ∈ range n, M n k * (dp k * r k) * (M n j - M k j) := by
    intro T
    simp only [operatorGeopotential, mul_add, sum_add_distrib]
    rw [← hps, integralAbove, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [integralBelow, integralAbove, integralAbove, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
  simp only [key, add_right_inj]
  constructor
  · intro h j hj
    have h1 := h (Pi.single j 1)
    simp only [Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq',
      mem_range, hj, ite_true] at h1
    have hj0 : R * (dp j / p j) * r j ≠ 0 :=
      mul_ne_zero (mul_ne_zero hR (div_ne_zero (hdp j hj) (hp j hj))) (hr j hj)
    have hpj := hp j hj
    exact mul_left_cancel₀ hj0 (h1.trans (by field_simp))
  · intro h T
    refine sum_congr rfl fun j hj => ?_
    have := hp j (mem_range.1 hj)
    rw [h j (mem_range.1 hj)]
    field_simp

/-! ### The layer sums of version 1 -/

/-- Sum over the layers above `k`, plus the part `a k` of layer `k` itself. -/
def layerAbove (a : ℕ → ℝ) (k j : ℕ) : ℝ := if j < k then 1 else if j = k then a k else 0

/-- Sum over the layers below `k`, plus the part `a k` of layer `k` itself. -/
def layerBelow (a : ℕ → ℝ) (k j : ℕ) : ℝ := if k < j then 1 else if j = k then a k else 0

/-- `GPGEO` on its finite-difference branch is a sum over the layers below, with `a = α / δ`. -/
theorem layerGeopotential_eq_sum {n i : ℕ} {R phis : ℝ} {T δ α : ℕ → ℝ} (hi : i < n)
    (hδ : δ i ≠ 0) :
    layerGeopotential n R phis T δ α i
      = phis + ∑ j ∈ range n, layerBelow (fun k => α k / δ k) i j * (R * T j * δ j) := by
  have h : ∀ j, layerBelow (fun k => α k / δ k) i j * (R * T j * δ j)
      = (if i < j then R * T j * δ j else 0) + if i = j then α i * (R * T i) else 0 := by
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [layerBelow, h, h.ne]
    · simp only [layerBelow, lt_irrefl, ite_false, ite_true]
      field_simp
      ring
    · simp [layerBelow, h.not_gt, h.ne, h.ne']
  have hf : (range n).filter (i < ·) = Ico (i + 1) n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [h, sum_add_distrib, ← sum_filter, hf]
  rw [filter_eq, ite_eq_left (mem_range.2 hi), sum_singleton, layerGeopotential, halfGeopotential,
    add_assoc]

/-- The two layer sums are adjoint for every `a`, which is why D4 needs no condition. For an
integral operator, `IntegratesByParts` says the same about the integrals above and below. -/
theorem layerBelow_adjoint (a : ℕ → ℝ) (k j : ℕ) : layerBelow a k j = layerAbove a j k := by
  rcases eq_or_ne j k with rfl | h
  · rfl
  · simp [layerBelow, layerAbove, h, h.symm]

/-- As an integral operator in the sense of this file, where the integral below is the whole minus
the integral above, the layer sums integrate by parts only with half of each layer on either
side. Version 1 uses `a = α / δ`, which is not 1/2, so its D4 rests on `layerBelow_adjoint`. -/
theorem layerAbove_integratesByParts_iff {n : ℕ} {a : ℕ → ℝ} :
    IntegratesByParts n (layerAbove a) ↔ ∀ k < n, a k = 1 / 2 := by
  constructor
  · intro h k hk
    have := h k hk k hk
    simp [layerAbove, hk] at this
    linarith
  · intro h k hk j hj
    rcases lt_trichotomy k j with h1 | rfl | h1
    · simp [layerAbove, hk, hj, h1, h1.not_gt, h1.ne']
    · norm_num [layerAbove, hk, h k hk]
    · simp [layerAbove, hk, hj, h1, h1.not_gt, h1.ne']

end Bjerknes.Column

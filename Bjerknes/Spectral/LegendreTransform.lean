module

public import Bjerknes.Spectral.GaussianLatitudes
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Rev

/-!
# The Legendre transform of one zonal wavenumber

For each zonal wavenumber `m` OpenIFS goes from spectral coefficients with `n = m, ..., N` to values on the Gaussian
latitudes (`LEINV`) and back (`LEDIR`). Both use only the northern hemisphere: the parts that are symmetric and
antisymmetric about the equator are treated apart. (`contrib/ectrans/src/trans/internal/`, CY48R1.1.)

* `symmetricPart_add`, `symmetricPart_sub` (`ASRE1B`) and `hemisphereAnalysis_eq` (`PRFI2B`, `LEDIR`): this gives the
  full sums.
* `analysis_synthesis_eq`: **to the grid and back gives the same coefficients**, if all rows are used and there are
  more rows than the truncation `N`.
* `sum_normSq_synthesis`: then **the squared norm is the same** in spectral space and on the grid.
* `analysis_synthesis_iff`: on a reduced grid, some rows near the poles leave out large `m`. For such an `m` the
  transforms do **not** give all coefficients back.

Everything is in exact arithmetic. The fast Legendre transform (`LUSEFLT`) is not included. The number of rows is
even.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset Complex

variable {m N H K : ℕ}

theorem legendre_neg {n : ℕ} (h : m ≤ n) (μ : ℝ) : legendre m n (-μ) = (-1) ^ (n - m) * legendre m n μ := by
  simp only [legendre, h, ite_true, neg_sq, legendrePoly, eval_neg_recPoly]
  ring

theorem legendre_self_pos (m : ℕ) {μ : ℝ} (h : μ ^ 2 < 1) : 0 < legendre m m μ := by
  have h₁ : 0 < √(1 - μ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h₂ : 0 < legendreScale m := prod_pos fun k _ => Real.sqrt_pos.2 (by positivity)
  have := legendre_add m 0 μ
  simp only [add_zero, legendrePoly, recPoly, Polynomial.eval_one, mul_one] at this
  rw [this]
  positivity

/-- From spectral coefficients to the value at one latitude (`LEINV` and `ASRE1B` together). -/
noncomputable def synthesis (m N : ℕ) (x : ℕ → ℂ) (μ : ℝ) : ℂ := ∑ n ∈ Icc m N, (legendre m n μ : ℂ) * x n

/-- The `K` rows nearest to the equator in each hemisphere, of `2 H` rows. `K` is `NDGLU(m)`: on a reduced grid the
rows near the poles do not carry large zonal wavenumbers. -/
def rows (H K : ℕ) : Finset (Fin (H + H)) := univ.filter fun j => H ≤ (j : ℕ) + K ∧ (j : ℕ) < H + K

/-- From values on `2 H` rows to spectral coefficients, summed over `rows H K` (`LEDIR` and `PRFI2B` together). -/
noncomputable def analysis (m H K : ℕ) (y : Fin (H + H) → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ rows H K,
    (latitudeWeight (H + H) j * legendre m n (latitude (H + H) j) : ℝ) * y j

/-! ### The program works on one hemisphere -/

/-- `PSOA1` of `LEINV`: the part that is symmetric about the equator. -/
noncomputable def symmetricPart (m N : ℕ) (x : ℕ → ℂ) (μ : ℝ) : ℂ :=
  ∑ n ∈ Icc m N with Even (n - m), (legendre m n μ : ℂ) * x n

/-- `PAOA1` of `LEINV`: the antisymmetric part. -/
noncomputable def antisymmetricPart (m N : ℕ) (x : ℕ → ℂ) (μ : ℝ) : ℂ :=
  ∑ n ∈ Icc m N with ¬Even (n - m), (legendre m n μ : ℂ) * x n

/-- **`ASRE1B`, northern row.** -/
theorem symmetricPart_add (m N : ℕ) (x : ℕ → ℂ) (μ : ℝ) :
    antisymmetricPart m N x μ + symmetricPart m N x μ = synthesis m N x μ := by
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

/-- **`ASRE1B`, southern row.** -/
theorem symmetricPart_sub (m N : ℕ) (x : ℕ → ℂ) (μ : ℝ) :
    symmetricPart m N x μ - antisymmetricPart m N x μ = synthesis m N x (-μ) := by
  rw [synthesis, ← sum_filter_add_sum_filter_not (Icc m N) (fun n => Even (n - m)), sub_eq_add_neg,
    antisymmetricPart, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun n hn => ?_ <;> rw [Finset.mem_filter, Finset.mem_Icc] at hn
  · rw [legendre_neg hn.1.1, hn.2.neg_one_pow, one_mul]
  · rw [legendre_neg hn.1.1, (Nat.not_even_iff_odd.1 hn.2).neg_one_pow]
    push_cast
    ring

/-- The row `i` of the northern hemisphere, counted from the pole. -/
def north (i : Fin H) : Fin (H + H) := Fin.castAdd H i

/-- `POA1` of `LEDIR`. The sum runs over northern rows. Even `n - m` use the sum of the two hemispheres (`PSIA`),
odd `n - m` the difference (`PAIA`). -/
noncomputable def hemisphereAnalysis (m H K : ℕ) (y : Fin (H + H) → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ univ.filter fun i : Fin H => H ≤ (i : ℕ) + K,
    (legendre m n (latitude (H + H) (north i)) : ℂ) * ((if Even (n - m) then y (north i) + y (north i).rev
      else y (north i) - y (north i).rev) * latitudeWeight (H + H) (north i))

theorem sum_eq_sum_hemispheres (f : Fin (H + H) → ℂ) : ∑ j, f j = ∑ i : Fin H, (f (north i) + f (north i).rev) := by
  rw [Fin.sum_univ_add, sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => congrArg f ?_
  ext
  simp [north]
  omega

/-- **The program computes `analysis`**, with half the number of products. -/
theorem hemisphereAnalysis_eq {n : ℕ} (h : m ≤ n) (y : Fin (H + H) → ℂ) :
    hemisphereAnalysis m H K y n = analysis m H K y n := by
  rw [analysis, hemisphereAnalysis, rows, sum_filter, sum_filter, sum_eq_sum_hemispheres]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2
  have e₁ : (north i : ℕ) = i := rfl
  have e₂ : ((north i).rev : ℕ) = H + H - (i + 1) := by rw [Fin.val_rev, e₁]
  rw [e₁, e₂, latitudeWeight_rev, latitude_rev, legendre_neg h]
  by_cases hi' : H ≤ (i : ℕ) + K
  · rw [ite_eq_left hi', ite_eq_left (show H ≤ (i : ℕ) + K ∧ (i : ℕ) < H + K from ⟨hi', by omega⟩),
      ite_eq_left (show H ≤ H + H - ((i : ℕ) + 1) + K ∧ H + H - ((i : ℕ) + 1) < H + K from ⟨by omega, by omega⟩)]
    split_ifs with he
    · rw [he.neg_one_pow]; push_cast; ring
    · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow]; push_cast; ring
  · rw [ite_eq_right hi', ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-! ### There and back -/

theorem rows_self (H : ℕ) : rows H H = univ := filter_true_of_mem fun j _ => ⟨by omega, j.2⟩

/-- What the two transforms do together, for any choice of rows. -/
theorem analysis_synthesis (x : ℕ → ℂ) (n : ℕ) :
    analysis m H K (fun j => synthesis m N x (latitude (H + H) j)) n
      = ∑ k ∈ Icc m N, ((∑ j ∈ rows H K, latitudeWeight (H + H) j
        * (legendre m n (latitude (H + H) j) * legendre m k (latitude (H + H) j)) : ℝ) : ℂ) * x k := by
  simp only [analysis, synthesis, mul_sum, ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **To the grid and back gives the same coefficients** if all rows are used and there are more rows than the
truncation. -/
theorem analysis_synthesis_eq (hN : N < H + H) (x : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc m N) :
    analysis m H H (fun j => synthesis m N x (latitude (H + H) j)) n = x n := by
  rw [analysis_synthesis]
  have hn' := Finset.mem_Icc.1 hn
  refine (sum_congr rfl fun k hk => ?_).trans (sum_ite_eq (Icc m N) n x |>.trans (ite_eq_left hn))
  rw [rows_self, sum_legendre_mul hn'.1 (Finset.mem_Icc.1 hk).1 (by have := (Finset.mem_Icc.1 hk).2; omega)]
  split_ifs <;> simp

/-- **On a reduced grid this fails.** If a wavenumber is left out on some rows, the transforms do not give the
coefficients back. -/
theorem analysis_synthesis_iff (hm : m ≤ N) (hN : N < H + H) (hK : K ≤ H) :
    (∀ x : ℕ → ℂ, ∀ n ∈ Icc m N, analysis m H K (fun j => synthesis m N x (latitude (H + H) j)) n = x n)
      ↔ K = H := by
  refine ⟨fun h => ?_, fun h x n hn => by rw [h]; exact analysis_synthesis_eq hN x hn⟩
  by_contra hne
  have h1 := h (Pi.single m 1) m (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
  rw [analysis_synthesis, sum_eq_single m (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
    fun hk => absurd (Finset.mem_Icc.2 ⟨le_rfl, hm⟩) hk, Pi.single_eq_same, mul_one, ofReal_eq_one] at h1
  have h2 := sum_legendre_mul (N := H + H) (le_refl m) (le_refl m) (by omega)
  rw [ite_eq_left rfl, ← sum_sdiff (subset_univ (rows H K)), h1] at h2
  have h3 : 0 < ∑ j ∈ univ \ rows H K, latitudeWeight (H + H) j
      * (legendre m m (latitude (H + H) j) * legendre m m (latitude (H + H) j)) := by
    refine sum_pos (fun j _ => mul_pos (latitudeWeight_pos j) ?_) ⟨⟨0, by omega⟩, ?_⟩
    · have := latitude_mem j
      have := legendre_self_pos m (show latitude (H + H) j ^ 2 < 1 by nlinarith [this.1, this.2])
      positivity
    · simp [rows]
      omega
  linarith

/-- **The squared norm is the same** in spectral space and on the grid. -/
theorem sum_normSq_synthesis (hN : N < H + H) (x : ℕ → ℂ) :
    ∑ j, latitudeWeight (H + H) j * normSq (synthesis m N x (latitude (H + H) j)) = ∑ n ∈ Icc m N, normSq (x n) := by
  apply ofReal_injective
  let s (j : Fin (H + H)) : ℂ := synthesis m N x (latitude (H + H) j)
  have h (n : ℕ) (hn : n ∈ Icc m N) : (normSq (x n) : ℂ)
      = ∑ j, (latitudeWeight (H + H) j : ℂ) * (legendre m n (latitude (H + H) j) * x n * starRingEnd ℂ (s j)) := by
    have hc := congrArg (starRingEnd ℂ) (analysis_synthesis_eq hN x hn)
    rw [analysis, rows_self, map_sum] at hc
    rw [normSq_eq_conj_mul_self, ← hc, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_ofReal]
    push_cast
    ring
  push_cast
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← sum_mul, normSq_eq_conj_mul_self]
  change _ * (starRingEnd ℂ (s j) * s j) = _
  rw [mul_comm (starRingEnd ℂ (s j))]
  rfl

end Bjerknes.Spectral

module

public import Bjerknes.Dynamics.SemiImplicitMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The semi-implicit system with implicit Coriolis terms

By default (`LIMPF = .TRUE.`) OpenIFS also treats the Coriolis terms implicitly. In spectral space this
couples the divergence `D` of total wavenumber `n` with the vorticity `Z` of `n - 1` and `n + 1`. For one
zonal wavenumber `m` and truncation `N` the equations are, in every layer,

* `(1 - i α n) Z n + (F⁻ n D (n-1) + F⁺ n D (n+1)) = RZ n`,
* `(1 - i α n) D n - (F⁻ n Z (n-1) + F⁺ n Z (n+1)) - c n (B D n) = RD n`.

`B` is the vertical matrix of `SemiImplicitMatrix`, and `c n ≤ 0` is `ZBDT2 * RLAPDI(n)`.
(`SPCIMPFINIT`, `SPCIMPFSOLVE` and `SPCIMPFPOST` in `arpifs/adiab/`, CY48R1.1.)

* `sum_coupling_symm`: with the weights `1 / (n (n + 1))` of kinetic energy, the coupling is symmetric.
  It enters the two equations with opposite signs, so it does no work.
* `energy_le`: so the solution has no more wind energy than the right-hand side.
* `existsUnique_solution`: and the system has exactly one solution.
* `solves_iff`: the program is right to remove the vorticity first, solve for the divergence alone and
  then compute the vorticity.

Some formulas are written for any field first, so that they can be evaluated with rational numbers.

The theorems need positive layer weights, `c n ≤ 0`, and that the form of `B` in these weights is not
negative. They do not need the eigenvalues of `B`, and they hold for every time step.

## Conventions

`n` runs from `max m 1` to `N`. The program also stores `n = 0` when `m = 0`. These are the global means of
vorticity and divergence, which are zero on a sphere, so they are left out here.
-/

@[expose] public section

namespace Bjerknes.Dynamics

open Finset Complex
open scoped ComplexConjugate

/-- `ZEPSI`. -/
noncomputable def epsilon (m n : ℕ) : ℝ := √(((n : ℝ) ^ 2 - m ^ 2) / (4 * n ^ 2 - 1))

section AnyField

variable {K : Type*} [Field K]

/-- `ZALPHA`; `f` is `2 * ZBDT * ROMEGA`. -/
def coriolisAlpha (f : K) (m n : ℕ) : K := f * m / (n * (n + 1))

/-- `ZFPLUS` below the truncation, for given values of `ZEPSI`. -/
def plusOf (f : K) (ε : ℕ → K) (n : ℕ) : K := f * n * ε (n + 1) / (n + 1)

/-- `ZFMINUS`, for given values of `ZEPSI`. -/
def minusOf (f : K) (ε : ℕ → K) (n : ℕ) : K := f * (n + 1) * ε n / n

/-- Coupling of wavenumber `n` with its neighbours among `a, ..., N`. -/
def couple (a N : ℕ) (minus plus x : ℕ → K) (n : ℕ) : K :=
  (if a < n then minus n * x (n - 1) else 0) + if n < N then plus n * x (n + 1) else 0

end AnyField

/-- `ZFPLUS` below the truncation. -/
noncomputable def coriolisPlus (f : ℝ) (m n : ℕ) : ℝ := plusOf f (epsilon m) n

/-- `ZFMINUS`. -/
noncomputable def coriolisMinus (f : ℝ) (m n : ℕ) : ℝ := minusOf f (epsilon m) n

/-- The coupling `F⁻ n x (n-1) + F⁺ n x (n+1)`, without the terms outside `max m 1, ..., N`. -/
noncomputable def coupling (f : ℝ) (m N : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  couple (max m 1) N (fun n => (coriolisMinus f m n : ℂ)) (fun n => (coriolisPlus f m n : ℂ)) x n

/-- `1 - i α n`. The program multiplies by `ZDENIM (1 + i ZALPHA)`, which is its inverse. -/
noncomputable def rotation (f : ℝ) (m n : ℕ) : ℂ := 1 - (coriolisAlpha f m n : ℝ) * I

theorem rotation_re (f : ℝ) (m n : ℕ) : (rotation f m n).re = 1 := by simp [rotation]

theorem rotation_ne_zero (f : ℝ) (m n : ℕ) : rotation f m n ≠ 0 := fun h => by
  simpa [h] using rotation_re f m n

theorem inv_rotation (f : ℝ) (m n : ℕ) :
    (rotation f m n)⁻¹ = (1 / (1 + coriolisAlpha f m n ^ 2) : ℝ)
      * (1 + (coriolisAlpha f m n : ℝ) * I) := by
  have h : (1 + ((coriolisAlpha f m n : ℝ) : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + coriolisAlpha f m n ^ 2 ≠ 0)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [rotation]
  push_cast
  field_simp
  linear_combination -((coriolisAlpha f m n : ℝ) : ℂ) ^ 2 * I_sq

/-- Weight of total wavenumber `n` in kinetic energy, up to a common factor. -/
noncomputable def energyWeight (n : ℕ) : ℝ := 1 / (n * (n + 1))

theorem energyWeight_pos {n : ℕ} (hn : 0 < n) : 0 < energyWeight n := by
  unfold energyWeight
  positivity

theorem weight_mul_coriolisPlus (f : ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    energyWeight n * coriolisPlus f m n = energyWeight (n + 1) * coriolisMinus f m (n + 1) := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [energyWeight, coriolisPlus, coriolisMinus, plusOf, minusOf]
  push_cast
  field_simp

/-- **The coupling is symmetric** in the weights of kinetic energy. -/
theorem sum_coupling_symm (f : ℝ) (m N : ℕ) (x y : ℕ → ℂ) :
    ∑ n ∈ Icc (max m 1) N, energyWeight n * (y n * coupling f m N x n)
      = ∑ n ∈ Icc (max m 1) N, energyWeight n * (x n * coupling f m N y n) := by
  have shift (u v : ℕ → ℂ) :
      ∑ n ∈ Icc (max m 1) N, energyWeight n
          * (u n * if max m 1 < n then coriolisMinus f m n * v (n - 1) else 0)
        = ∑ n ∈ Icc (max m 1) N, energyWeight n
          * (v n * if n < N then coriolisPlus f m n * u (n + 1) else 0) := by
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, ← sum_filter]
    refine (sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_).symm
    · simp only [mem_filter, Finset.mem_Icc]
      omega
    · intro a _ b _ h
      omega
    · simp only [mem_filter, Finset.mem_Icc]
      exact fun b hb => ⟨b - 1, by omega, by omega⟩
    · intro n hn
      simp only [mem_filter, Finset.mem_Icc] at hn
      have h : (energyWeight n * coriolisPlus f m n : ℂ)
          = energyWeight (n + 1) * coriolisMinus f m (n + 1) := by
        exact_mod_cast weight_mul_coriolisPlus f m (by omega)
      rw [Nat.add_sub_cancel]
      linear_combination v n * u (n + 1) * h
  simp only [coupling, couple, mul_add, sum_add_distrib]
  rw [shift y x, shift x y, add_comm]

/-- The coupling moves energy between vorticity and divergence and adds none. -/
theorem sum_coupling_cancel (f : ℝ) (m N : ℕ) (z d : ℕ → ℂ) :
    ∑ n ∈ Icc (max m 1) N, energyWeight n * (conj (z n) * coupling f m N d n).re
      = ∑ n ∈ Icc (max m 1) N, energyWeight n * (conj (d n) * coupling f m N z n).re := by
  have hconj (x : ℕ → ℂ) (n : ℕ) :
      coupling f m N (fun n => conj (x n)) n = conj (coupling f m N x n) := by
    simp only [coupling, couple, map_add, apply_ite conj, map_mul, conj_ofReal, map_zero]
  have := congrArg re (sum_coupling_symm f m N d fun n => conj (z n))
  simp only [hconj, re_sum, re_ofReal_mul] at this
  rw [this]
  exact sum_congr rfl fun n _ => by simp [mul_re]

variable {ι : Type*} [Fintype ι]

/-- `B` applied to a complex vector. -/
noncomputable def applyReal (B : Matrix ι ι ℝ) (x : ι → ℂ) (k : ι) : ℂ := ∑ j, B k j * x j

/-- The implicit equations for vorticity `Z` and divergence `D`, as functions of `n` and layer. -/
def Solves (f : ℝ) (m N : ℕ) (c : ℕ → ℝ) (B : Matrix ι ι ℝ) (RZ RD Z D : ℕ → ι → ℂ) : Prop :=
  ∀ n ∈ Icc (max m 1) N, ∀ k,
    rotation f m n * Z n k + coupling f m N (D · k) n = RZ n k ∧
    rotation f m n * D n k - coupling f m N (Z · k) n - c n * applyReal B (D n) k = RD n k

/-- Energy of the rotational and divergent wind, with weights `W` of the layers. -/
noncomputable def windEnergy (m N : ℕ) (W : ι → ℝ) (Z D : ℕ → ι → ℂ) : ℝ :=
  ∑ k, W k * ∑ n ∈ Icc (max m 1) N, energyWeight n * (normSq (Z n k) + normSq (D n k))

theorem re_form_nonneg {W : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB : ∀ x : ι → ℝ, 0 ≤ ∑ k, W k * x k * B.mulVec x k) (x : ι → ℂ) :
    0 ≤ ∑ k, W k * (conj (x k) * applyReal B x k).re := by
  have h := add_nonneg (hB fun k => (x k).re) (hB fun k => (x k).im)
  rw [← sum_add_distrib] at h
  convert h using 2 with k
  simp only [applyReal, Matrix.mulVec, dotProduct, mul_re, conj_re, conj_im, re_sum, im_sum, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  ring

variable {f : ℝ} {m N : ℕ} {c : ℕ → ℝ} {B : Matrix ι ι ℝ} {W : ι → ℝ} {RZ RD Z D : ℕ → ι → ℂ}

/-- **The solve does not add wind energy**: the solution has at most the wind energy of the right-hand
side. The right-hand side already contains the pressure gradient of the known temperature, so this does
not bound the wind by the wind before the step. -/
theorem energy_le (hW : ∀ k, 0 ≤ W k) (hc : ∀ n, c n ≤ 0)
    (hB : ∀ x : ι → ℝ, 0 ≤ ∑ k, W k * x k * B.mulVec x k) (h : Solves f m N c B RZ RD Z D) :
    windEnergy m N W Z D ≤ windEnergy m N W RZ RD := by
  -- Multiply by the conjugate of the solution: the coupling cancels.
  have cancel (k : ι) := sum_coupling_cancel f m N (Z · k) (D · k)
  have vertical : ∑ k, W k * ∑ n ∈ Icc (max m 1) N,
      energyWeight n * (c n * (conj (D n k) * applyReal B (D n) k).re) ≤ 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_nonpos fun n hn => ?_
    have hn' : 0 < n := by have := (Finset.mem_Icc.1 hn).1; omega
    have := mul_nonneg (mul_nonneg (energyWeight_pos hn').le (neg_nonneg.2 (hc n)))
      (re_form_nonneg hB (D n))
    rw [mul_sum] at this
    rw [← neg_nonneg, ← sum_neg_distrib]
    exact this.trans_eq (sum_congr rfl fun k _ => by ring)
  have work : windEnergy m N W Z D ≤ ∑ k, W k * ∑ n ∈ Icc (max m 1) N,
      energyWeight n * ((conj (Z n k) * RZ n k).re + (conj (D n k) * RD n k).re) := by
    have : ∑ k, W k * ∑ n ∈ Icc (max m 1) N,
        energyWeight n * ((conj (Z n k) * RZ n k).re + (conj (D n k) * RD n k).re)
        = windEnergy m N W Z D - ∑ k, W k * ∑ n ∈ Icc (max m 1) N,
          energyWeight n * (c n * (conj (D n k) * applyReal B (D n) k).re) := by
      rw [windEnergy, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      rw [← sub_eq_zero, ← sum_sub_distrib]
      have hk := cancel k
      rw [← sub_eq_zero, ← sum_sub_distrib] at hk
      rw [← hk]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨h₁, h₂⟩ := h n hn k
      rw [← h₁, ← h₂]
      simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im, rotation, one_re,
        one_im, ofReal_re, ofReal_im, I_re, I_im, normSq_apply]
      ring
    rw [this]
    linarith
  have young : ∑ k, W k * ∑ n ∈ Icc (max m 1) N,
      energyWeight n * ((conj (Z n k) * RZ n k).re + (conj (D n k) * RD n k).re)
      ≤ (windEnergy m N W Z D + windEnergy m N W RZ RD) / 2 := by
    rw [windEnergy, windEnergy, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add, mul_div_assoc, ← sum_add_distrib, sum_div]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (hW k)
    have hn' : 0 < n := by have := (Finset.mem_Icc.1 hn).1; omega
    rw [← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (energyWeight_pos hn').le
    simp only [mul_re, conj_re, conj_im, normSq_apply]
    nlinarith [sq_nonneg ((Z n k).re - (RZ n k).re), sq_nonneg ((Z n k).im - (RZ n k).im),
      sq_nonneg ((D n k).re - (RD n k).re), sq_nonneg ((D n k).im - (RD n k).im)]
  linarith

theorem windEnergy_eq_zero (hW : ∀ k, 0 < W k) (h : windEnergy m N W Z D ≤ 0) :
    ∀ n ∈ Icc (max m 1) N, ∀ k, Z n k = 0 ∧ D n k = 0 := by
  have pos {n : ℕ} (hn : n ∈ Icc (max m 1) N) : 0 < energyWeight n :=
    energyWeight_pos (by have := (Finset.mem_Icc.1 hn).1; omega)
  have term (k : ι) (n : ℕ) (hn : n ∈ Icc (max m 1) N) :
      0 ≤ energyWeight n * (normSq (Z n k) + normSq (D n k)) :=
    mul_nonneg (pos hn).le (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  have sums (k : ι) (_ : k ∈ univ) := mul_nonneg (hW k).le (sum_nonneg (term k))
  intro n hn k
  have h₁ := (sum_eq_zero_iff_of_nonneg sums).1 (le_antisymm h (sum_nonneg sums)) k (mem_univ k)
  have h₂ := (sum_eq_zero_iff_of_nonneg (term k)).1
    ((mul_eq_zero.1 h₁).resolve_left (hW k).ne') n hn
  have h₃ := (mul_eq_zero.1 h₂).resolve_left (pos hn).ne'
  have := normSq_nonneg (Z n k)
  have := normSq_nonneg (D n k)
  exact ⟨normSq_eq_zero.1 (by linarith), normSq_eq_zero.1 (by linarith)⟩

theorem coupling_congr {x y : ℕ → ℂ} (h : ∀ n ∈ Icc (max m 1) N, x n = y n) {n : ℕ}
    (hn : n ∈ Icc (max m 1) N) : coupling f m N x n = coupling f m N y n := by
  rw [Finset.mem_Icc] at hn
  unfold coupling couple
  congr 1 <;> split_ifs <;> try rfl
  · rw [h (n - 1) (Finset.mem_Icc.2 (by omega))]
  · rw [h (n + 1) (Finset.mem_Icc.2 (by omega))]

/-- A combination of solutions solves the equations for the combined right-hand side. -/
theorem Solves.add_smul {RZ' RD' Z' D' : ℕ → ι → ℂ} (a : ℂ) (h : Solves f m N c B RZ RD Z D)
    (h' : Solves f m N c B RZ' RD' Z' D') :
    Solves f m N c B (RZ + a • RZ') (RD + a • RD') (Z + a • Z') (D + a • D') := by
  intro n hn k
  obtain ⟨h₁, h₂⟩ := h n hn k
  obtain ⟨h₃, h₄⟩ := h' n hn k
  have hC (x y : ℕ → ι → ℂ) : coupling f m N ((x + a • y) · k) n
      = coupling f m N (x · k) n + a * coupling f m N (y · k) n := by
    simp only [coupling, couple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hV : applyReal B ((D + a • D') n) k = applyReal B (D n) k + a * applyReal B (D' n) k := by
    simp only [applyReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hC, hC, hV]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · linear_combination h₁ + a * h₃
  · linear_combination h₂ + a * h₄

/-- Two solutions agree. -/
theorem solution_unique (hW : ∀ k, 0 < W k) (hc : ∀ n, c n ≤ 0)
    (hB : ∀ x : ι → ℝ, 0 ≤ ∑ k, W k * x k * B.mulVec x k) {Z' D' : ℕ → ι → ℂ}
    (h : Solves f m N c B RZ RD Z D) (h' : Solves f m N c B RZ RD Z' D') :
    ∀ n ∈ Icc (max m 1) N, ∀ k, Z n k = Z' n k ∧ D n k = D' n k := by
  have := energy_le (fun k => (hW k).le) hc hB (h.add_smul (-1) h')
  intro n hn k
  have := windEnergy_eq_zero hW (this.trans_eq (by simp [windEnergy])) n hn k
  simpa [← sub_eq_add_neg, sub_eq_zero] using this

/-- **The implicit equations have exactly one solution**, for every right-hand side, every time step and
every rotation rate. Values of `n` outside `max m 1, ..., N` do not take part and are set to zero. -/
theorem existsUnique_solution (hW : ∀ k, 0 < W k) (hc : ∀ n, c n ≤ 0)
    (hB : ∀ x : ι → ℝ, 0 ≤ ∑ k, W k * x k * B.mulVec x k) (RZ RD : ℕ → ι → ℂ) :
    ∃! X : (ℕ → ι → ℂ) × (ℕ → ι → ℂ), Solves f m N c B RZ RD X.1 X.2 ∧
      ∀ n ∉ Icc (max m 1) N, X.1 n = 0 ∧ X.2 n = 0 := by
  classical
  let I := {n // n ∈ Icc (max m 1) N}
  let ext (x : I → ι → ℂ) (n : ℕ) : ι → ℂ := if h : n ∈ Icc (max m 1) N then x ⟨n, h⟩ else 0
  have ext_in (x : I → ι → ℂ) {n : ℕ} (h : n ∈ Icc (max m 1) N) : ext x n = x ⟨n, h⟩ :=
    dite_eq_left h
  have ext_out (x : I → ι → ℂ) {n : ℕ} (h : n ∉ Icc (max m 1) N) : ext x n = 0 := dite_eq_right h
  have ext_add (a : ℂ) (x y : I → ι → ℂ) : ext (x + a • y) = ext x + a • ext y := by
    funext n
    by_cases h : n ∈ Icc (max m 1) N
    · simp only [Pi.add_apply, Pi.smul_apply, ext_in _ h]
    · simp only [Pi.add_apply, Pi.smul_apply, ext_out _ h, smul_zero, add_zero]
  let Lz (Z D : ℕ → ι → ℂ) (n : ℕ) (k : ι) : ℂ :=
    rotation f m n * Z n k + coupling f m N (D · k) n
  let Ld (Z D : ℕ → ι → ℂ) (n : ℕ) (k : ι) : ℂ :=
    rotation f m n * D n k - coupling f m N (Z · k) n - c n * applyReal B (D n) k
  have self (Z D : ℕ → ι → ℂ) : Solves f m N c B (Lz Z D) (Ld Z D) Z D := fun n _ k => ⟨rfl, rfl⟩
  let L : ((I → ι → ℂ) × (I → ι → ℂ)) →ₗ[ℂ] (I → ι → ℂ) × (I → ι → ℂ) :=
    IsLinearMap.mk' (fun X => (fun n => Lz (ext X.1) (ext X.2) n, fun n => Ld (ext X.1) (ext X.2) n)) <| by
      have key (a : ℂ) (X Y : (I → ι → ℂ) × (I → ι → ℂ)) (n : I) (k : ι) :
          Lz (ext (X.1 + a • Y.1)) (ext (X.2 + a • Y.2)) n k
              = Lz (ext X.1) (ext X.2) n k + a * Lz (ext Y.1) (ext Y.2) n k ∧
            Ld (ext (X.1 + a • Y.1)) (ext (X.2 + a • Y.2)) n k
              = Ld (ext X.1) (ext X.2) n k + a * Ld (ext Y.1) (ext Y.2) n k := by
        rw [ext_add, ext_add]
        exact (self (ext X.1) (ext X.2)).add_smul a (self (ext Y.1) (ext Y.2)) n n.2 k
      constructor
      · intro X Y
        ext n k
        · simpa using (key 1 X Y n k).1
        · simpa using (key 1 X Y n k).2
      · intro a X
        have zero := key (-1) 0 0
        ext n k
        · have h₀ := (key (-1) X X n k).1
          have h₁ := (key a 0 X n k).1
          simp only [neg_smul, one_smul, add_neg_cancel, neg_mul, one_mul] at h₀
          simpa [h₀] using h₁
        · have h₀ := (key (-1) X X n k).2
          have h₁ := (key a 0 X n k).2
          simp only [neg_smul, one_smul, add_neg_cancel, neg_mul, one_mul] at h₀
          simpa [h₀] using h₁
  have inj : Function.Injective L := by
    intro X Y h
    have hs (X : (I → ι → ℂ) × (I → ι → ℂ)) :
        Solves f m N c B (ext (L X).1) (ext (L X).2) (ext X.1) (ext X.2) := by
      intro n hn k
      rw [ext_in (L X).1 hn, ext_in (L X).2 hn]
      exact ⟨rfl, rfl⟩
    have := solution_unique hW hc hB (hs X) (h ▸ hs Y)
    ext n k
    · simpa only [ext_in _ n.2] using (this n n.2 k).1
    · simpa only [ext_in _ n.2] using (this n n.2 k).2
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.1 inj (fun n => RZ n, fun n => RD n)
  refine ⟨(ext X.1, ext X.2), ⟨fun n hn k => ?_, fun n hn => ⟨ext_out _ hn, ext_out _ hn⟩⟩, ?_⟩
  · exact ⟨congrFun (congrFun (congrArg Prod.fst hX) ⟨n, hn⟩) k,
      congrFun (congrFun (congrArg Prod.snd hX) ⟨n, hn⟩) k⟩
  · rintro ⟨Z', D'⟩ ⟨h, h₀⟩
    have same := solution_unique hW hc hB h (Z' := ext X.1) (D' := ext X.2) fun n hn k =>
      ⟨congrFun (congrFun (congrArg Prod.fst hX) ⟨n, hn⟩) k,
        congrFun (congrFun (congrArg Prod.snd hX) ⟨n, hn⟩) k⟩
    ext n k
    · by_cases hn : n ∈ Icc (max m 1) N
      · exact (same n hn k).1
      · exact congrFun ((h₀ n hn).1.trans (ext_out _ hn).symm) k
    · by_cases hn : n ∈ Icc (max m 1) N
      · exact (same n hn k).2
      · exact congrFun ((h₀ n hn).2.trans (ext_out _ hn).symm) k

/-- The form of `siOperator` is that of its matrix, so the theorems above apply to the vertical matrix of
OpenIFS under the same conditions as `isUnit_siSystem`. -/
theorem siMatrix_form_nonneg {L : ℕ} {M : ℕ → ℕ → ℝ} {R κ Tr pr : ℝ} {r dp p : ℕ → ℝ}
    (h : ∀ D : ℕ → ℝ,
      0 ≤ ∑ k ∈ range L, layerWeight L M r dp k * D k * siOperator L M R κ Tr pr r dp p D k)
    (x : Fin L → ℝ) :
    0 ≤ ∑ k : Fin L, layerWeight L M r dp k * x k * (siMatrix L M R κ Tr pr r dp p).mulVec x k := by
  let y (j : ℕ) : ℝ := if hj : j < L then x ⟨j, hj⟩ else 0
  have hy : x = fun j : Fin L => y j := by
    funext j
    simp [y]
  rw [hy]
  simp only [siMatrix_mulVec]
  rw [Fin.sum_univ_eq_sum_range
    fun k => layerWeight L M r dp k * y k * siOperator L M R κ Tr pr r dp p y k]
  exact h y

/-! ### Removing the vorticity -/

/-- Vorticity after `SPCIMPFINIT`. -/
noncomputable def initVorticity (f : ℝ) (m : ℕ) (RZ : ℕ → ι → ℂ) (n : ℕ) (k : ι) : ℂ :=
  RZ n k / rotation f m n

/-- Vorticity after `SPCIMPFPOST`, from the vorticity of `SPCIMPFINIT` and the new divergence. -/
noncomputable def postVorticity (f : ℝ) (m N : ℕ) (V D : ℕ → ι → ℂ) (n : ℕ) (k : ι) : ℂ :=
  V n k - coupling f m N (D · k) n / rotation f m n

/-- **Removing the vorticity first is correct.** `(Z, D)` solves the equations exactly when `D` solves
the system that couples `n` with `n - 2` and `n + 2`, and `Z` is what `SPCIMPFPOST` computes from it. The
term added to `RD` is `PSPAUX`. -/
theorem solves_iff : Solves f m N c B RZ RD Z D ↔ ∀ n ∈ Icc (max m 1) N, ∀ k,
    Z n k = postVorticity f m N (initVorticity f m RZ) D n k ∧
    rotation f m n * D n k + coupling f m N (fun j => coupling f m N (D · k) j / rotation f m j) n
        - c n * applyReal B (D n) k
      = RD n k + coupling f m N (initVorticity f m RZ · k) n := by
  have first (n : ℕ) (k : ι) : rotation f m n * Z n k + coupling f m N (D · k) n = RZ n k ↔
      Z n k = postVorticity f m N (initVorticity f m RZ) D n k := by
    have := rotation_ne_zero f m n
    rw [postVorticity, initVorticity, ← sub_div, eq_div_iff this, eq_sub_iff_add_eq, mul_comm]
  have split (k : ι) (n : ℕ) : coupling f m N (postVorticity f m N (initVorticity f m RZ) D · k) n
      = coupling f m N (initVorticity f m RZ · k) n
        - coupling f m N (fun j => coupling f m N (D · k) j / rotation f m j) n := by
    simp only [coupling, couple, postVorticity]
    split_ifs <;> ring
  constructor
  · intro h n hn k
    refine ⟨(first n k).1 (h n hn k).1, ?_⟩
    have h₂ := (h n hn k).2
    rw [coupling_congr (fun j hj => (first j k).1 (h j hj k).1) hn, split] at h₂
    linear_combination h₂
  · intro h n hn k
    refine ⟨(first n k).2 (h n hn k).1, ?_⟩
    rw [coupling_congr (fun j hj => (h j hj k).1) hn, split]
    linear_combination (h n hn k).2

end Bjerknes.Dynamics

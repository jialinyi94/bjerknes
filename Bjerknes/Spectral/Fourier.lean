module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp

/-!
# The Fourier transform along one row

On each row OpenIFS turns Fourier coefficients into values at equally spaced longitudes (`FTINV`) and back (`FTDIR`).
The formulas are those that the header of `FFT992` gives. (`contrib/ectrans/src/trans/`, CY48R1.1.)

* `fourierAnalysis_synthesis`: **to the grid and back gives the same coefficients** if the row has more than `2 M`
  points, where `M` is the largest wavenumber. `SETUP_GEOM` chooses `M` (`NMEN`) in this way.
* `sum_sq_fourierSynthesis`: then the mean square on the row is the sum of the squares of the coefficients.
* `hasDerivAt_fourierSynthesis`: multiplying by `i m` gives the derivative in the east-west direction (`FSC`).

Only the sums are written here. That the fast algorithm computes them is not proved.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset Complex ComplexConjugate

/-- The longitude of point `i` of a row with `L` points. -/
noncomputable def longitude (L : ℕ) (i : Fin L) : ℝ := 2 * Real.pi * i / L

/-- The value at longitude `l` of a real field with Fourier coefficients `F 0, ..., F M`. At the grid points this is
the sum of `FFT992` with `ISIGN = 1` if `2 M < L`, after `FTINV` has set the coefficients above `M` to zero. -/
noncomputable def fourierSynthesis (M : ℕ) (F : ℕ → ℂ) (l : ℝ) : ℝ :=
  (F 0).re + ∑ m ∈ Icc 1 M, 2 * (F m * exp (m * l * I)).re

/-- The sum of `FFT992` with `ISIGN = -1`. Only `2 m < L` is meant: `FTDIR` sets the others to zero. -/
noncomputable def fourierAnalysis {L : ℕ} (f : Fin L → ℝ) (m : ℕ) : ℂ :=
  (∑ i, f i * exp (-(m * longitude L i * I))) / L

variable {L M : ℕ}

/-- The sum of a wave over the row is zero unless the grid sees it as a constant. -/
theorem sum_exp_longitude (k : ℤ) (hL : 0 < L) :
    ∑ i : Fin L, exp (k * longitude L i * I) = if (L : ℤ) ∣ k then (L : ℂ) else 0 := by
  have hp := isPrimitiveRoot_exp L hL.ne'
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  set z : ℂ := exp (2 * Real.pi * I / L) ^ k with hz
  have e (i : Fin L) : exp (k * longitude L i * I) = z ^ (i : ℕ) := by
    rw [hz, ← exp_intCast_mul, ← exp_natCast_mul, longitude]
    congr 1
    push_cast
    field_simp
  rw [sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range (fun i => z ^ i)]
  split_ifs with h
  · rw [hz, (hp.zpow_eq_one_iff_dvd k).2 h]
    simp
  · have h1 : z ≠ 1 := fun h' => h ((hp.zpow_eq_one_iff_dvd k).1 h')
    have h2 : z ^ L = 1 := by rw [hz, ← zpow_natCast, zpow_comm, zpow_natCast, hp.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- **To the grid and back along one row** gives the same coefficients if `2 M < L`. -/
theorem fourierAnalysis_synthesis {F : ℕ → ℂ} (h0 : (F 0).im = 0) (hM : 2 * M < L) {m : ℕ} (hm : m ≤ M) :
    fourierAnalysis (fun i : Fin L => fourierSynthesis M F (longitude L i)) m = F m := by
  have hL : 0 < L := by omega
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hF0 : ((F 0).re : ℂ) = F 0 := Complex.ext (by simp) (by simp [h0])
  have hc (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + conj w := by rw [add_conj]
  have row (i : Fin L) : (fourierSynthesis M F (longitude L i) : ℂ) * exp (-(m * longitude L i * I))
      = F 0 * exp ((-m : ℤ) * longitude L i * I) + ∑ k ∈ Icc 1 M, (F k * exp ((k - m : ℤ) * longitude L i * I)
        + conj (F k) * exp ((-k - m : ℤ) * longitude L i * I)) := by
    rw [fourierSynthesis, ofReal_add, hF0, ofReal_sum, add_mul, sum_mul]
    congr 1
    · congr 2; push_cast; ring
    · refine sum_congr rfl fun k _ => ?_
      have e₁ : exp (k * longitude L i * I) * exp (-(m * longitude L i * I)) = exp ((k - m : ℤ) * longitude L i * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      have e₂ : conj (exp (k * longitude L i * I)) * exp (-(m * longitude L i * I))
          = exp ((-k - m : ℤ) * longitude L i * I) := by
        rw [← exp_conj, ← exp_add]; congr 1; simp; ring
      rw [hc, map_mul, ← e₁, ← e₂]
      ring
  rw [fourierAnalysis, sum_congr rfl fun i _ => row i, sum_add_distrib, sum_comm, ← mul_sum, sum_exp_longitude _ hL]
  have h0' (k : ℤ) (hk : |k| < L) : (L : ℤ) ∣ k ↔ k = 0 :=
    ⟨fun h => Int.eq_zero_of_abs_lt_dvd h hk, by rintro rfl; simp⟩
  have h1 (k : ℕ) (hk : k ∈ Icc 1 M) : ¬(L : ℤ) ∣ -k - m := by
    rw [Finset.mem_Icc] at hk
    rw [h0' _ (by rw [abs_lt]; omega)]
    omega
  have h2 (k : ℕ) (hk : k ∈ Icc 1 M) : (L : ℤ) ∣ k - m ↔ k = m := by
    rw [Finset.mem_Icc] at hk
    rw [h0' _ (by rw [abs_lt]; omega)]
    omega
  have h3 : (L : ℤ) ∣ (-m : ℤ) ↔ m = 0 := by
    rw [h0' _ (by rw [abs_lt]; omega)]
    omega
  have s1 : ∑ k ∈ Icc 1 M, ∑ i : Fin L, (F k * exp ((k - m : ℤ) * longitude L i * I)
      + conj (F k) * exp ((-k - m : ℤ) * longitude L i * I)) = ∑ k ∈ Icc 1 M, if k = m then F m * L else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_exp_longitude _ hL, sum_exp_longitude _ hL, ite_eq_right (h1 k hk),
      mul_zero, add_zero, if_congr (h2 k hk) rfl rfl]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [s1, sum_ite_eq', if_congr h3 rfl rfl, div_eq_iff hL']
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · simp
  · rw [ite_eq_right hm'.ne', ite_eq_left (Finset.mem_Icc.2 ⟨hm', hm⟩), mul_zero, zero_add]

theorem fourierSynthesis_mul_ofReal (M : ℕ) (F : ℕ → ℂ) (c l : ℝ) :
    fourierSynthesis M (fun m => F m * c) l = fourierSynthesis M F l * c := by
  simp only [fourierSynthesis, add_mul, sum_mul, re_mul_ofReal]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [mul_right_comm, re_mul_ofReal, ← mul_assoc]

/-- **`FSC`, derivative in the east-west direction**: multiplying the coefficients by `i m`. -/
theorem hasDerivAt_fourierSynthesis (M : ℕ) (F : ℕ → ℂ) (l : ℝ) :
    HasDerivAt (fourierSynthesis M F) (fourierSynthesis M (fun m => m * I * F m) l) l := by
  have h (m : ℕ) : HasDerivAt (fun l : ℝ => 2 * (F m * exp (m * l * I)).re) (2 * (m * I * F m * exp (m * l * I)).re) l := by
    have h1 : HasDerivAt (fun l : ℝ => F m * exp (m * l * I)) (m * I * F m * exp (m * l * I)) l := by
      have := ((((hasDerivAt_id (l : ℂ)).const_mul (m : ℂ)).mul_const I).cexp.const_mul (F m)).comp_ofReal
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      ring
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt l h1).const_mul 2
  have := (HasDerivAt.fun_sum (u := Icc 1 M) fun m _ => h m).const_add (F 0).re
  refine this.congr_deriv ?_
  simp [fourierSynthesis]

/-- **Parseval along one row.** -/
theorem sum_sq_fourierSynthesis {F : ℕ → ℂ} (h0 : (F 0).im = 0) (hM : 2 * M < L) :
    (∑ i : Fin L, fourierSynthesis M F (longitude L i) ^ 2) / L = normSq (F 0) + ∑ m ∈ Icc 1 M, 2 * normSq (F m) := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key (m : ℕ) (hm : m ≤ M) := fourierAnalysis_synthesis h0 hM hm
  set f : Fin L → ℝ := fun i => fourierSynthesis M F (longitude L i) with hf
  have h (m : ℕ) (hm : m ≤ M) : (normSq (F m) : ℝ) = (∑ i, f i * (F m * exp (m * longitude L i * I)).re) / L := by
    have h1 : (normSq (F m) : ℂ) = ∑ i, (f i : ℂ) * (F m * exp (m * longitude L i * I)) / L := by
      have hk := congrArg conj (key m hm)
      rw [fourierAnalysis, map_div₀, map_sum, conj_natCast] at hk
      rw [normSq_eq_conj_mul_self, ← hk, div_mul_eq_mul_div, sum_mul, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, conj_ofReal, ← exp_conj]
      have : conj (-(m * longitude L i * I) : ℂ) = m * longitude L i * I := by simp
      rw [this]
      ring
    have h2 := congrArg Complex.re h1
    rw [ofReal_re, re_sum] at h2
    rw [h2, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [div_natCast_re, re_ofReal_mul]
  have e (i : Fin L) : f i ^ 2 = f i * (F 0 * exp ((0 : ℕ) * longitude L i * I)).re
      + ∑ m ∈ Icc 1 M, 2 * (f i * (F m * exp (m * longitude L i * I)).re) := by
    rw [pow_two]
    nth_rw 2 [hf]
    simp only [fourierSynthesis, mul_add, mul_sum]
    simp [mul_left_comm]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_comm, add_div, ← h 0 (Nat.zero_le _), sum_div]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [h m (Finset.mem_Icc.1 hm).2, ← mul_sum, mul_div_assoc]

end Bjerknes.Spectral

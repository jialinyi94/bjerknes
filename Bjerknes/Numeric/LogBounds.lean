module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor

/-!
# Rational bounds for the logarithm

`logBounds prec terms r` computes two rational numbers, and `logBounds_spec` proves that
`Real.log r` lies between them for every rational `r ≥ 1`. The bounds are executable, so real
formulas that contain logarithms can be compared with floating-point programs.

The method writes `r = 2 ^ m * s` with `1 ≤ s`, and sums the series
`log ((1 + z) / (1 - z)) = 2 * (z + z ^ 3 / 3 + ...)` with `z = (s - 1) / (s + 1)`.
Intermediate results are rounded outwards to multiples of `2 ^ (-prec)` to keep them small.
-/

@[expose] public section

namespace Bjerknes.Numeric

open Finset

/-- The largest multiple of `2 ^ (-prec)` that is at most `q`. -/
def roundDown (prec : ℕ) (q : ℚ) : ℚ := ⌊q * 2 ^ prec⌋ / 2 ^ prec

/-- The smallest multiple of `2 ^ (-prec)` that is at least `q`. -/
def roundUp (prec : ℕ) (q : ℚ) : ℚ := ⌈q * 2 ^ prec⌉ / 2 ^ prec

theorem roundDown_le (prec : ℕ) (q : ℚ) : roundDown prec q ≤ q := by
  rw [roundDown, div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_roundUp (prec : ℕ) (q : ℚ) : q ≤ roundUp prec q := by
  rw [roundUp, le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem roundDown_nonneg (prec : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ roundDown prec q := by
  have : (0 : ℤ) ≤ ⌊q * 2 ^ prec⌋ := Int.floor_nonneg.2 (by positivity)
  have : (0 : ℚ) ≤ ⌊q * 2 ^ prec⌋ := by exact_mod_cast this
  unfold roundDown
  positivity

/-- `1 / (2 * i + 1) + w / (2 * i + 3) + ...` with `n` terms, plus `w ^ n * c`. -/
def tail (w c : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => c
  | n + 1, i => 1 / (2 * i + 1) + w * tail w c n (i + 1)

/-- `tail`, with every step rounded down. -/
def tailLower (prec : ℕ) (w c : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => c
  | n + 1, i => roundDown prec (1 / (2 * i + 1) + w * tailLower prec w c n (i + 1))

/-- `tail`, with every step rounded up. -/
def tailUpper (prec : ℕ) (w c : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => c
  | n + 1, i => roundUp prec (1 / (2 * i + 1) + w * tailUpper prec w c n (i + 1))

theorem tail_eq (w c : ℚ) (n i : ℕ) :
    tail w c n i = ∑ j ∈ range n, w ^ j / (2 * (i + j : ℕ) + 1) + w ^ n * c := by
  induction n generalizing i with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail, ih, sum_range_succ', mul_add, mul_sum]
    have : ∀ j : ℕ, w * (w ^ j / (2 * ((i + 1 + j : ℕ) : ℚ) + 1))
        = w ^ (j + 1) / (2 * ((i + (j + 1) : ℕ) : ℚ) + 1) := by
      intro j
      rw [show i + 1 + j = i + (j + 1) by ring]
      ring
    simp only [this]
    simp
    ring

theorem tailLower_nonneg (prec : ℕ) {w c : ℚ} (hw : 0 ≤ w) (hc : 0 ≤ c) (n i : ℕ) :
    0 ≤ tailLower prec w c n i := by
  induction n generalizing i with
  | zero => exact hc
  | succ n ih =>
    have := ih (i + 1)
    exact roundDown_nonneg _ (by positivity)

theorem tail_nonneg {w c : ℚ} (hw : 0 ≤ w) (hc : 0 ≤ c) (n i : ℕ) : 0 ≤ tail w c n i := by
  induction n generalizing i with
  | zero => exact hc
  | succ n ih =>
    have := ih (i + 1)
    rw [tail]
    positivity

theorem tailLower_le (prec : ℕ) {w w' c : ℚ} (hw : 0 ≤ w) (hww : w ≤ w') (hc : 0 ≤ c)
    (n i : ℕ) : tailLower prec w c n i ≤ tail w' c n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    refine (roundDown_le _ _).trans ?_
    have := mul_le_mul hww (ih (i + 1)) (tailLower_nonneg prec hw hc n (i + 1)) (hw.trans hww)
    rw [tail]
    linarith

theorem le_tailUpper (prec : ℕ) {w w' c c' : ℚ} (hw : 0 ≤ w) (hww : w ≤ w') (hc : 0 ≤ c)
    (hcc : c ≤ c') (n i : ℕ) : tail w c n i ≤ tailUpper prec w' c' n i := by
  induction n generalizing i with
  | zero => exact hcc
  | succ n ih =>
    refine le_trans ?_ (le_roundUp _ _)
    have := mul_le_mul hww (ih (i + 1)) (tail_nonneg hw hc n (i + 1)) (hw.trans hww)
    rw [tail]
    linarith

/-- Lower bound for `log s`, intended for `1 ≤ s ≤ 2`. -/
def logLowerNear (prec terms : ℕ) (s : ℚ) : ℚ :=
  let z := roundDown prec ((s - 1) / (s + 1))
  2 * z * tailLower prec (z ^ 2) 0 terms 0

/-- Upper bound for `log s`, intended for `1 ≤ s ≤ 2`. -/
def logUpperNear (prec terms : ℕ) (s : ℚ) : ℚ :=
  let z := (s - 1) / (s + 1)
  let w := roundUp prec (z ^ 2)
  2 * roundUp prec z * tailUpper prec w (roundUp prec (1 / (1 - z ^ 2))) terms 0

private theorem series_eq (z c : ℚ) (n : ℕ) :
    ((2 * z * tail (z ^ 2) c n 0 : ℚ) : ℝ) =
      2 * (∑ i ∈ range n, (z : ℝ) ^ (2 * i + 1) / (2 * i + 1) + (z : ℝ) ^ (2 * n + 1) * c) := by
  rw [tail_eq]
  push_cast
  rw [mul_assoc, mul_add, mul_sum]
  congr 2
  · refine sum_congr rfl fun j _ => ?_
    rw [zero_add]
    ring
  · ring

private theorem ratio_eq {s : ℚ} (hs : 1 ≤ s) :
    (1 + ((((s - 1) / (s + 1) : ℚ)) : ℝ)) / (1 - (((s - 1) / (s + 1) : ℚ) : ℝ)) = s := by
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : (s : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem logLowerNear_le (prec terms : ℕ) {s : ℚ} (hs : 1 ≤ s) :
    (logLowerNear prec terms s : ℝ) ≤ Real.log s := by
  set z := (s - 1) / (s + 1) with hz
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz₁ : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hd₀ := roundDown_nonneg prec hz₀
  have hd := roundDown_le prec z
  have key : logLowerNear prec terms s ≤ 2 * z * tail (z ^ 2) 0 terms 0 := by
    refine mul_le_mul (by linarith) (tailLower_le prec (by positivity) (by gcongr) le_rfl _ _)
      (tailLower_nonneg prec (by positivity) le_rfl _ _) (by positivity)
  have h := Real.sum_range_le_log_div (x := z) (by exact_mod_cast hz₀) (by exact_mod_cast hz₁) terms
  rw [ratio_eq hs] at h
  calc (logLowerNear prec terms s : ℝ) ≤ ((2 * z * tail (z ^ 2) 0 terms 0 : ℚ) : ℝ) := by
        exact_mod_cast key
    _ ≤ Real.log s := by
        rw [series_eq]
        push_cast
        linarith

theorem le_logUpperNear (prec terms : ℕ) {s : ℚ} (hs : 1 ≤ s) :
    Real.log s ≤ (logUpperNear prec terms s : ℝ) := by
  set z := (s - 1) / (s + 1) with hz
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz₁ : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hw₁ : 0 < 1 - z ^ 2 := by nlinarith
  have hc : 0 ≤ 1 / (1 - z ^ 2) := by positivity
  have key : 2 * z * tail (z ^ 2) (1 / (1 - z ^ 2)) terms 0 ≤ logUpperNear prec terms s := by
    have hu := le_roundUp prec z
    refine mul_le_mul (by linarith)
      (le_tailUpper prec (by positivity) (le_roundUp _ _) hc (le_roundUp _ _) _ _)
      (tail_nonneg (by positivity) hc _ _) (by linarith)
  have h := Real.log_div_le_sum_range_add (x := z) (by exact_mod_cast hz₀)
    (by exact_mod_cast hz₁) terms
  rw [ratio_eq hs] at h
  calc Real.log s ≤ ((2 * z * tail (z ^ 2) (1 / (1 - z ^ 2)) terms 0 : ℚ) : ℝ) := by
        rw [series_eq]
        push_cast
        rw [mul_one_div]
        linarith
    _ ≤ (logUpperNear prec terms s : ℝ) := by exact_mod_cast key

/-- Rational lower and upper bounds for `log r`, for `1 ≤ r`. -/
def logBounds (prec terms : ℕ) (r : ℚ) : ℚ × ℚ :=
  let m := Nat.log 2 ⌊r⌋₊
  let s := r / 2 ^ m
  (m * logLowerNear prec terms 2 + logLowerNear prec terms s,
    m * logUpperNear prec terms 2 + logUpperNear prec terms s)

/-- `logBounds` encloses the logarithm. -/
theorem logBounds_spec (prec terms : ℕ) {r : ℚ} (hr : 1 ≤ r) :
    ((logBounds prec terms r).1 : ℝ) ≤ Real.log r ∧
      Real.log r ≤ ((logBounds prec terms r).2 : ℝ) := by
  set m := Nat.log 2 ⌊r⌋₊ with hm
  have hfloor : ⌊r⌋₊ ≠ 0 := (Nat.floor_pos.2 hr).ne'
  have hpow : (2 : ℚ) ^ m ≤ r := by
    calc (2 : ℚ) ^ m = ((2 ^ m : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (⌊r⌋₊ : ℚ) := by exact_mod_cast Nat.pow_log_le_self 2 hfloor
      _ ≤ r := Nat.floor_le (by linarith)
  have hs : 1 ≤ r / 2 ^ m := by rwa [le_div_iff₀ (by positivity), one_mul]
  have hlog : Real.log r = m * Real.log (2 : ℚ) + Real.log ((r / 2 ^ m : ℚ) : ℝ) := by
    have hr₀ : (r : ℝ) ≠ 0 := by
      have : (0 : ℚ) < r := by linarith
      exact_mod_cast this.ne'
    push_cast
    rw [Real.log_div hr₀ (by positivity), Real.log_pow]
    ring
  have l₂ := logLowerNear_le prec terms (s := 2) (by norm_num)
  have u₂ := le_logUpperNear prec terms (s := 2) (by norm_num)
  have ls := logLowerNear_le prec terms hs
  have us := le_logUpperNear prec terms hs
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  rw [hlog]
  constructor
  · simp only [logBounds, ← hm]
    push_cast at *
    gcongr
  · simp only [logBounds, ← hm]
    push_cast at *
    gcongr

end Bjerknes.Numeric

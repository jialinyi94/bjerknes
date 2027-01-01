module

public import Bjerknes.Column.Continuous
public import Bjerknes.Column.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Error of the discrete column in an isothermal atmosphere (D3)

The exact solution is `isothermalGeopotential`; `IsHydrostatic.eq_isothermalGeopotential` proves
that it solves the continuous equations.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Exact geopotential at pressure `q` in an isothermal column with surface pressure `ps`.
Meaningful for `0 < ps` and `0 < q` only. -/
noncomputable def isothermalGeopotential (R T phis ps q : ℝ) : ℝ :=
  phis + R * T * Real.log (ps / q)

/-- The exact solution used here is the solution of the continuous equations. -/
theorem IsHydrostatic.eq_isothermalGeopotential {g R z₁ z₂ T₀ : ℝ} {p ρ : ℝ → ℝ}
    (h : IsHydrostatic g R z₁ z₂ p ρ fun _ => T₀) (hR : 0 < R) (hz : z₁ ≤ z₂) :
    g * z₂ = isothermalGeopotential R T₀ (g * z₁) (p z₁) (p z₂) := by
  rw [isothermalGeopotential, ← h.isothermal_thickness hR hz]
  ring

section Series

private theorem hasSum_telescope :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (n + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by positivity]
  have h : ∀ N : ℕ, ∑ n ∈ range N, 1 / (((n : ℝ) + 1) * (n + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [h]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem hasSum_alpha {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) * (1 / (((n : ℝ) + 1) * (n + 2))))
      (1 + (1 - x) / x * Real.log (1 - x)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h' := ((hasSum_nat_add_iff' 1).2 h).div_const x
  convert h.sub h' using 1
  · ext n
    push_cast
    field_simp
    ring
  · simp
    field_simp
    ring

/-- The error of `alpha` relative to the logarithm at the mean pressure, with
`x = (p (i + 1) - p i) / p (i + 1)`. -/
theorem alpha_error_bounds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 ≤ 1 + (1 - x) / x * Real.log (1 - x) + Real.log (1 - x / 2) ∧
      1 + (1 - x) / x * Real.log (1 - x) + Real.log (1 - x / 2) ≤ (1 - Real.log 2) * x ^ 2 := by
  -- Coefficients of the power series. The first one is zero and none is negative.
  let c : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * (n + 2)) - (1 / 2) ^ (n + 1) / (n + 1)
  have hc : ∀ n, 0 ≤ c n := by
    intro n
    have h : (n : ℝ) + 2 ≤ 2 ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self (n := n + 1)
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (n + 2) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ n + 1)
    rw [div_div, mul_comm] at this
    exact sub_nonneg.2 this
  have hc0 : c 0 = 0 := by norm_num [c]
  have hsum : HasSum (fun n => x ^ (n + 1) * c n)
      (1 + (1 - x) / x * Real.log (1 - x) + Real.log (1 - x / 2)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one
      (abs_lt.2 ⟨by linarith, by linarith⟩ : |x / 2| < 1)
    convert (hasSum_alpha h0 h1).sub h using 1
    · ext n
      simp only [c, div_pow, one_pow]
      ring
    · ring
  have hsum1 : HasSum c (1 - Real.log 2) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (by norm_num [abs_lt] : |(1 / 2 : ℝ)| < 1)
    have e : -Real.log (1 - 1 / 2) = Real.log 2 := by
      rw [← Real.log_inv]
      norm_num
    rw [e] at h
    exact hasSum_telescope.sub h
  refine ⟨hsum.nonneg fun n => mul_nonneg (by positivity) (hc n), ?_⟩
  refine hasSum_le (fun n => ?_) hsum (hsum1.mul_right (x ^ 2)) |>.trans_eq (by ring)
  rcases n with _ | n
  · simp [hc0]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (by omega)) (hc _)

end Series

variable {n i : ℕ} {R T phis toppres alphaTop : ℝ} {p : ℕ → ℝ}

/-- **D3, half levels.** Without the special top layer above, half-level values are exact. -/
theorem halfGeopotential_isothermal {k : ℕ} (hk : k ≤ n) (h0 : 0 < p k)
    (hp : ∀ i < n, p i < p (i + 1)) (hs : ¬ IsSpecialTop toppres p k) :
    halfGeopotential n R phis (fun _ => T) (delta toppres p) k
      = isothermalGeopotential R T phis (p n) (p k) := by
  induction hk using Nat.decreasingInduction with
  | self => simp [isothermalGeopotential, h0.ne']
  | of_succ k hk ih =>
    have h1 : 0 < p (k + 1) := h0.trans (hp k hk)
    have hn : 0 < p n := h1.trans_le (pressure_le_of_le hp hk le_rfl)
    rw [halfGeopotential_eq_add hk, ih h1 fun h => absurd h.1 (by omega),
      delta_of_not_special hs, isothermalGeopotential, isothermalGeopotential,
      Real.log_div hn.ne' h1.ne', Real.log_div h1.ne' h0.ne', Real.log_div hn.ne' h0.ne']
    ring

/-- The error of a layer value, for any `α`, relative to the exact geopotential at pressure `q`. -/
theorem layerGeopotential_sub_isothermal (hi : i < n) (hp0 : 0 < p (i + 1))
    (hp : ∀ i < n, p i < p (i + 1)) (α : ℕ → ℝ) {q : ℝ} (hq : 0 < q) :
    layerGeopotential n R phis (fun _ => T) (delta toppres p) α i
        - isothermalGeopotential R T phis (p n) q
      = R * T * (α i + Real.log (q / p (i + 1))) := by
  have hn : 0 < p n := hp0.trans_le (pressure_le_of_le hp hi le_rfl)
  rw [layerGeopotential, halfGeopotential_isothermal hi hp0 hp fun h => absurd h.1 (by omega),
    isothermalGeopotential, isothermalGeopotential, Real.log_div hn.ne' hp0.ne',
    Real.log_div hn.ne' hq.ne', Real.log_div hq.ne' hp0.ne']
  ring

/-- **D3, layers, `LAPRXPK` true.** The layer value is at least the exact geopotential at the
mean pressure, and exceeds it by at most `(1 - log 2) R T (Δp / p (i + 1)) ^ 2`. -/
theorem layerGeopotential_isothermal_error (hi : i < n) (hRT : 0 ≤ R * T) (h0 : 0 < p i)
    (hp : ∀ i < n, p i < p (i + 1)) (hs : ¬ IsSpecialTop toppres p i) :
    let δ := delta toppres p
    let e := layerGeopotential n R phis (fun _ => T) δ (alpha toppres alphaTop p) i
      - isothermalGeopotential R T phis (p n) (meanPressure p i)
    0 ≤ e ∧ e ≤ (1 - Real.log 2) * (R * T) * (diff p i / p (i + 1)) ^ 2 := by
  intro δ e
  have h1 : 0 < p (i + 1) := h0.trans (hp i hi)
  have hd : 0 < diff p i := sub_pos.2 (hp i hi)
  set x := diff p i / p (i + 1) with hx
  have hx0 : 0 < x := div_pos hd h1
  have hx1 : 1 - x = p i / p (i + 1) := by rw [hx, diff]; field_simp; ring
  have hx2 : 1 - x / 2 = meanPressure p i / p (i + 1) := by
    rw [hx, diff, meanPressure]; field_simp; ring
  have hlt : x < 1 := by linarith [div_pos h0 h1]
  have hα : alpha toppres alphaTop p i = 1 + (1 - x) / x * Real.log (1 - x) := by
    rw [alpha, ite_eq_right hs, delta_of_not_special hs, hx1, ← inv_div (p i), Real.log_inv, hx]
    field_simp
    ring
  have he : e = R * T * (1 + (1 - x) / x * Real.log (1 - x) + Real.log (1 - x / 2)) := by
    rw [hx2, ← hα]
    exact layerGeopotential_sub_isothermal hi h1 hp _ (by rw [meanPressure]; linarith)
  obtain ⟨lo, up⟩ := alpha_error_bounds hx0 hlt
  rw [he]
  exact ⟨mul_nonneg hRT lo, (mul_le_mul_of_nonneg_left up hRT).trans_eq (by ring)⟩

/-- **D3, top layer, `LAPRXPK` true, zero pressure at the top.** The error is zero for
`alphaTop = log 2` and `(1 - log 2) R T` for `alphaTop = 1`. -/
theorem layerGeopotential_isothermal_error_top (hn : 0 < n) (htoppres : 0 ≤ toppres)
    (h0 : p 0 = 0) (hp : ∀ i < n, p i < p (i + 1)) :
    layerGeopotential n R phis (fun _ => T) (delta toppres p) (alpha toppres alphaTop p) 0
        - isothermalGeopotential R T phis (p n) (meanPressure p 0)
      = (alphaTop - Real.log 2) * (R * T) := by
  have h1 : 0 < p (0 + 1) := h0 ▸ hp 0 hn
  have hm : meanPressure p 0 = p (0 + 1) / 2 := by rw [meanPressure, h0, zero_add]
  rw [layerGeopotential_sub_isothermal hn h1 hp _ (by rw [hm]; linarith), hm,
    alpha_of_special ⟨rfl, h0 ▸ htoppres⟩, div_right_comm, div_self h1.ne', one_div, Real.log_inv]
  ring

/-- **D3, layers, `LAPRXPK` false.** At the pressure `exp (-α) p (i + 1)` the layer value is
exact, for any `α`. -/
theorem layerGeopotential_isothermal_alphaPressure (hi : i < n) (h1 : 0 < p (i + 1))
    (hp : ∀ i < n, p i < p (i + 1)) (α : ℕ → ℝ) :
    layerGeopotential n R phis (fun _ => T) (delta toppres p) α i
      = isothermalGeopotential R T phis (p n) (alphaPressure p α i) := by
  have hq : 0 < alphaPressure p α i := mul_pos (Real.exp_pos _) h1
  rw [← sub_eq_zero, layerGeopotential_sub_isothermal hi h1 hp α hq, alphaPressure,
    mul_div_cancel_right₀ _ h1.ne', Real.log_exp]
  ring

end Bjerknes.Column

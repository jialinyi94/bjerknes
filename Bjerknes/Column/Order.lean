module

public import Bjerknes.Column.Defs

/-!
# Ordering of the discrete column (D2)

If pressure increases downwards and temperature is positive, geopotential increases upwards, and
each layer value lies strictly between the values at the two half levels around it.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

variable {n i : ℕ} {R phis toppres alphaTop : ℝ} {T δ α p : ℕ → ℝ}

/-- When half-level pressure increases downwards across layer `i`. -/
theorem halfPressure_lt_succ {A B : ℕ → ℝ} {ps : ℝ} (h : 0 < diff A i + diff B i * ps) :
    halfPressure A B ps i < halfPressure A B ps (i + 1) := by
  simp only [diff, halfPressure] at *
  linarith

/-- Pressure at a level is at most the pressure at any level below it. -/
theorem pressure_le_of_le (hp : ∀ i < n, p i < p (i + 1)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    p j ≤ p k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (hp k hk).le

theorem delta_pos (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    0 < delta toppres p i := by
  rw [delta_of_not_special hs]
  exact Real.log_pos ((one_lt_div h0).2 hp)

theorem alpha_pos (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    0 < alpha toppres alphaTop p i := by
  have hd : 0 < diff p i := sub_pos.2 hp
  refine pos_of_mul_pos_left ?_ hd.le
  rw [alpha_mul_diff hs hd.ne', delta_of_not_special hs]
  have h := Real.log_lt_sub_one_of_pos (div_pos (h0.trans hp) h0) ((one_lt_div h0).2 hp).ne'
  have := mul_lt_mul_of_pos_left h h0
  rw [mul_sub, mul_div_cancel₀ _ h0.ne'] at this
  rw [diff]
  linarith

theorem alpha_lt_delta (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i)
    (hp : p i < p (i + 1)) : alpha toppres alphaTop p i < delta toppres p i := by
  have hd : 0 < diff p i := sub_pos.2 hp
  have hb := h0.trans hp
  refine lt_of_mul_lt_mul_right ?_ hd.le
  rw [alpha_mul_diff hs hd.ne', delta_of_not_special hs]
  have h := Real.log_lt_sub_one_of_pos (div_pos h0 hb) ((div_lt_one hb).2 hp).ne
  rw [← inv_div, Real.log_inv] at h
  have := mul_lt_mul_of_pos_left h hb
  rw [mul_sub, inv_div, mul_div_cancel₀ _ hb.ne'] at this
  rw [diff]
  linarith

/-- **D2, one layer**, for any `δ` and `α` with `0 < α i < δ i`. In the special top layer this is
the condition `alphaTop < log (p 1 / toppres)`. -/
theorem layerGeopotential_between (hi : i < n) (hR : 0 < R) (hT : 0 < T i) (hα : 0 < α i)
    (hαδ : α i < δ i) :
    halfGeopotential n R phis T δ (i + 1) < layerGeopotential n R phis T δ α i ∧
      layerGeopotential n R phis T δ α i < halfGeopotential n R phis T δ i := by
  have hRT : 0 < R * T i := mul_pos hR hT
  rw [halfGeopotential_eq_add hi, layerGeopotential]
  constructor
  · linarith [mul_pos hα hRT]
  · linarith [mul_lt_mul_of_pos_right hαδ hRT]

/-- **D2, one layer**, for the OpenIFS `delta` and `alpha` below the special top layer. -/
theorem layerGeopotential_between_of_not_special (hi : i < n) (hR : 0 < R) (hT : 0 < T i)
    (hs : ¬ IsSpecialTop toppres p i) (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    let δ := delta toppres p
    let φ := layerGeopotential n R phis T δ (alpha toppres alphaTop p)
    halfGeopotential n R phis T δ (i + 1) < φ i ∧ φ i < halfGeopotential n R phis T δ i :=
  layerGeopotential_between hi hR hT (alpha_pos hs h0 hp) (alpha_lt_delta hs h0 hp)

/-- **D2, whole column.** Half-level geopotential strictly decreases with the level index. -/
theorem halfGeopotential_lt {j k : ℕ} (hjk : j < k) (hk : k ≤ n) (hR : 0 < R)
    (hT : ∀ i < n, 0 < T i) (hδ : ∀ i < n, 0 < δ i) :
    halfGeopotential n R phis T δ k < halfGeopotential n R phis T δ j := by
  have : 0 < ∑ i ∈ Ico j k, R * T i * δ i := by
    refine sum_pos (fun i hi => ?_) (nonempty_Ico.2 hjk)
    have := (mem_Ico.1 hi).2.trans_le hk
    exact mul_pos (mul_pos hR (hT i this)) (hδ i this)
  rw [halfGeopotential, halfGeopotential, ← sum_Ico_consecutive _ hjk.le hk]
  linarith

end Bjerknes.Column

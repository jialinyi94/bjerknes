module

public import Bjerknes.Column.Defs

/-!
# Identities of the discrete column

* `sum_layerGeopotential_mul` (D4): energy conversion, for any `δ` and `α`.
* `sum_layerGeopotential_mul_diff_B` (D5): the pressure-gradient identity.
* `column_energy_identity`, `column_energy_identity_zero_top` (D6): the column energy identity.

D6 is a statement about the energy *stored* in one column. The defect it shows for
`alphaTop ≠ 1` does not mean that the model fails to conserve energy: what the model's energy
conservation needs from a single column is D4, which holds for every `alphaTop`.

D5 and D6 are algebraic. They hold because of how `alpha` and `rtgr` are built from `delta`,
whatever number `delta` is, so they do not assume that pressure is positive. In a physical column
`0 ≤ toppres` and pressure is positive below the top.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

variable {n : ℕ} {R phis : ℝ} {T : ℕ → ℝ}

/-- **D4, energy conversion.** With `D i` the mass divergence of layer `i`, the bracket on the
right is the one used for vertical motion in `GPCTY`. No assumption on `δ` or `α` is needed. -/
theorem sum_layerGeopotential_mul (n : ℕ) (R phis : ℝ) (T δ α D : ℕ → ℝ) :
    ∑ i ∈ range n, layerGeopotential n R phis T δ α i * D i
      = phis * ∑ i ∈ range n, D i
        + ∑ i ∈ range n, R * T i * (δ i * ∑ j ∈ range i, D j + α i * D i) := by
  induction n generalizing phis with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ range n, layerGeopotential (n + 1) R phis T δ α i * D i
        = layerGeopotential n R (phis + R * T n * δ n) T δ α i * D i := by
      intro i hi
      rw [layerGeopotential, layerGeopotential, halfGeopotential_succ (mem_range.1 hi)]
    rw [sum_range_succ, sum_congr rfl h, ih, sum_range_succ, sum_range_succ, layerGeopotential,
      halfGeopotential_surface]
    ring

/-- The stored-energy identity with every defect written out, for any `δ` and `α`. -/
theorem sum_layerGeopotential_mul_diff (n : ℕ) (R phis : ℝ) (T δ α p : ℕ → ℝ) :
    ∑ i ∈ range n, layerGeopotential n R phis T δ α i * diff p i
        + halfGeopotential n R phis T δ 0 * p 0
      = phis * p n + ∑ i ∈ range n, R * T i * diff p i
        - ∑ i ∈ range n, R * T i * (diff p i - p i * δ i - α i * diff p i) := by
  have hsum : ∀ m, ∑ i ∈ range m, diff p i = p m - p 0 := fun m => sum_range_sub p m
  rw [sum_layerGeopotential_mul, hsum, halfGeopotential, ← range_eq_Ico, add_mul, sum_mul,
    add_sub_assoc, ← sum_sub_distrib]
  simp only [hsum]
  have : ∀ i, R * T i * diff p i - R * T i * (diff p i - p i * δ i - α i * diff p i)
      = R * T i * (δ i * (p i - p 0) + α i * diff p i) + R * T i * δ i * p 0 := by
    intro i; ring
  simp only [this, sum_add_distrib]
  ring

/-- **D6, column energy identity**, when the pressure at the top is above `toppres`. The
continuous identity has the same form. -/
theorem column_energy_identity {toppres alphaTop : ℝ} {p : ℕ → ℝ} (htop : toppres < p 0)
    (hp : ∀ i < n, p i < p (i + 1)) :
    let δ := delta toppres p
    let α := alpha toppres alphaTop p
    ∑ i ∈ range n, layerGeopotential n R phis T δ α i * diff p i
        + halfGeopotential n R phis T δ 0 * p 0
      = phis * p n + ∑ i ∈ range n, R * T i * diff p i := by
  intro δ α
  rw [sum_layerGeopotential_mul_diff, sub_eq_self]
  refine sum_eq_zero fun i hi => ?_
  have hs : ¬ IsSpecialTop toppres p i := fun h => absurd h.2 (not_le.2 htop)
  have := alpha_mul_diff (alphaTop := alphaTop) hs (sub_pos.2 (hp i (mem_range.1 hi))).ne'
  simp only [δ, α, this]
  ring

/-- **D6, column energy identity**, when the pressure at the top is zero. The last term is the
defect caused by the special top layer. It vanishes when `alphaTop = 1`. It is a defect in stored
energy only, not a failure of the model's energy conservation (see the top of this file). -/
theorem column_energy_identity_zero_top {toppres alphaTop : ℝ} {p : ℕ → ℝ} (hn : 0 < n)
    (htoppres : 0 ≤ toppres) (h0 : p 0 = 0) (hp : ∀ i < n, p i < p (i + 1)) :
    let δ := delta toppres p
    let α := alpha toppres alphaTop p
    ∑ i ∈ range n, layerGeopotential n R phis T δ α i * diff p i
      = phis * p n + ∑ i ∈ range n, R * T i * diff p i - (1 - alphaTop) * (R * T 0) * p 1 := by
  intro δ α
  have key := sum_layerGeopotential_mul_diff n R phis T δ α p
  rw [h0, mul_zero, add_zero] at key
  rw [key]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.2 hn)]
  · have hs : IsSpecialTop toppres p 0 := ⟨rfl, by rw [h0]; exact htoppres⟩
    simp only [α, alpha_of_special hs, diff, h0]
    ring
  · intro i hi hi0
    have hs : ¬ IsSpecialTop toppres p i := fun h => hi0 h.1
    have := alpha_mul_diff (alphaTop := alphaTop) hs (sub_pos.2 (hp i (mem_range.1 hi))).ne'
    simp only [δ, α, this]
    ring

/-- **D5, pressure gradient**, one layer. In the special top layer it needs `B 0 = 0` and
`(1 - alphaTop) * B 1 = 0`. -/
theorem rtgr_mul_diff {toppres alphaTop ps : ℝ} {A B : ℕ → ℝ} {i : ℕ}
    (hp : diff (halfPressure A B ps) i ≠ 0)
    (htop : IsSpecialTop toppres (halfPressure A B ps) i → B 0 = 0 ∧ (1 - alphaTop) * B 1 = 0) :
    let p := halfPressure A B ps
    rtgr toppres A B ps i * diff p i
      = delta toppres p i * B i + alpha toppres alphaTop p i * diff B i := by
  intro p
  by_cases hs : IsSpecialTop toppres p i
  · obtain ⟨h0, h1⟩ := htop hs
    obtain rfl : i = 0 := hs.1
    rw [alpha_of_special hs, h0]
    have hr : rtgr toppres A B ps 0 = diff B 0 / diff p 0 := ite_eq_left hs
    rw [hr, div_mul_cancel₀ _ hp, diff, h0]
    linarith
  · have hα : alpha toppres alphaTop p i = 1 - p i / diff p i * delta toppres p i := ite_eq_right hs
    rw [hα]
    simp only [rtgr, p, ite_eq_right hs]
    field_simp
    simp only [diff, halfPressure]
    ring

/-- **D5, pressure gradient**, whole column. This is the single-column part of the
angular-momentum argument. -/
theorem sum_layerGeopotential_mul_diff_B {toppres alphaTop ps : ℝ} {A B : ℕ → ℝ}
    (hB0 : B 0 = 0) (hBn : B n = 1) (hp : ∀ i < n, diff (halfPressure A B ps) i ≠ 0)
    (htop : halfPressure A B ps 0 ≤ toppres → (1 - alphaTop) * B 1 = 0) :
    let p := halfPressure A B ps
    ∑ i ∈ range n, layerGeopotential n R phis T (delta toppres p) (alpha toppres alphaTop p) i
        * diff B i
      = phis + ∑ i ∈ range n, R * T i * (rtgr toppres A B ps i * diff p i) := by
  intro p
  have hsum : ∀ m, ∑ i ∈ range m, diff B i = B m := fun m => by
    rw [← sub_zero (B m), ← hB0]
    exact sum_range_sub B m
  rw [sum_layerGeopotential_mul, hsum, hBn, mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hsum, rtgr_mul_diff (alphaTop := alphaTop) (hp i (mem_range.1 hi)) fun h => ⟨hB0, htop h.2⟩]

end Bjerknes.Column

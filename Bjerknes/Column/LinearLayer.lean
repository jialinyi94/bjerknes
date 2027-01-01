module

public import Bjerknes.Column.Conservation
public import Bjerknes.Column.Order
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A discretisation with temperature linear in pressure within each layer

OpenIFS takes temperature as constant within a layer. Here it varies linearly with pressure,
`T i + b i * (q - meanPressure p i)`, where `T i` is still the mass-weighted mean of the layer. The
slope `b` may be chosen freely in N1; `neighbourSlope` takes it from the layers above and below.

* `linear_column_energy_identity` (N1): the column energy identity still holds, for any slopes.
* `linearHalf_exact` (N2): if temperature is linear in pressure, half levels are exact.
* `constant_error`, `constant_error_ne_zero` (N2): the OpenIFS scheme then has a non-zero error,
  outside its special top layer.
* `sum_linearLayer_mul` (N3): the vertical-motion term that goes with the new scheme.

This is a result about one column. In a full model the vertical motion would have to change as N3
says, and the pressure gradient would need a matching change that is not worked out here.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Geopotential thickness of layer `i`. -/
noncomputable def linearThickness (R : ℝ) (p T b : ℕ → ℝ) (i : ℕ) : ℝ :=
  R * ((T i - b i * meanPressure p i) * Real.log (p (i + 1) / p i) + b i * diff p i)

/-- Mass-weighted mean of geopotential in layer `i`, relative to the base of the layer. -/
noncomputable def linearOffset (R : ℝ) (p T b : ℕ → ℝ) (i : ℕ) : ℝ :=
  R * T i - p i * linearThickness R p T b i / diff p i

/-- Geopotential at half level `k ≤ n`. -/
noncomputable def linearHalf (n : ℕ) (R phis : ℝ) (p T b : ℕ → ℝ) (k : ℕ) : ℝ :=
  phis + ∑ j ∈ Ico k n, linearThickness R p T b j

/-- Geopotential of layer `i < n`. -/
noncomputable def linearLayer (n : ℕ) (R phis : ℝ) (p T b : ℕ → ℝ) (i : ℕ) : ℝ :=
  linearHalf n R phis p T b (i + 1) + linearOffset R p T b i

/-- The layer above, or the layer itself at the top. -/
def above (i : ℕ) : ℕ := i - 1

/-- The layer below, or the layer itself at the bottom. -/
def below (n i : ℕ) : ℕ := min (i + 1) (n - 1)

/-- The slope of temperature between the layers above and below. It is one-sided in the top and
bottom layers. For a single layer there is no slope to take, and the quotient `0 / 0` gives 0. -/
noncomputable def neighbourSlope (n : ℕ) (p T : ℕ → ℝ) (i : ℕ) : ℝ :=
  (T (below n i) - T (above i)) / (meanPressure p (below n i) - meanPressure p (above i))

variable {n i k : ℕ} {R phis : ℝ} {p T b : ℕ → ℝ}

section Meaning

/-- The integral of `R T / q` for temperature `a + c q`. -/
theorem integral_linear {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (R a c : ℝ) :
    ∫ q in x..y, R * (a + c * q) / q = R * (a * Real.log (y / x) + c * (y - x)) := by
  have h0 : ∀ q ∈ Set.uIcc x y, q ≠ 0 := fun q hq => ((lt_min hx hy).trans_le hq.1).ne'
  have e : Set.EqOn (fun q => R * (a + c * q) / q) (fun q => R * a * (1 / q) + R * c)
      (Set.uIcc x y) := fun q hq => by
    have := h0 q hq
    change R * (a + c * q) / q = R * a * (1 / q) + R * c
    field_simp
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add
    ((intervalIntegral.intervalIntegrable_one_div h0 continuousOn_id).const_mul _) (by simp),
    intervalIntegral.integral_const_mul, integral_one_div_of_pos hx hy,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `linearThickness` is the hypsometric integral of the linear temperature profile. -/
theorem linearThickness_eq_integral (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    linearThickness R p T b i
      = ∫ q in p i..p (i + 1), R * (T i + b i * (q - meanPressure p i)) / q := by
  have e : ∀ q, R * (T i + b i * (q - meanPressure p i)) / q
      = R * (T i - b i * meanPressure p i + b i * q) / q := fun q => by ring
  simp only [e]
  rw [integral_linear h0 (h0.trans hp), linearThickness, diff]

/-- `linearOffset` is the mass-weighted mean over the layer of geopotential relative to the base,
for the linear temperature profile. N1 holds because of this, as D6 does for constant temperature. -/
theorem linearOffset_eq_mean (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    linearOffset R p T b i
      = (∫ q in p i..p (i + 1), ∫ s in q..p (i + 1),
          R * (T i + b i * (s - meanPressure p i)) / s) / diff p i := by
  have hb : 0 < p (i + 1) := h0.trans hp
  have hd : diff p i ≠ 0 := (sub_pos.2 hp).ne'
  set a := T i - b i * meanPressure p i with ha
  have inner : ∀ q ∈ Set.uIcc (p i) (p (i + 1)),
      (∫ s in q..p (i + 1), R * (T i + b i * (s - meanPressure p i)) / s)
        = R * a * Real.log (p (i + 1)) + R * b i * p (i + 1)
          - (R * a * Real.log q + R * b i * q) := fun q hq => by
    rw [Set.uIcc_of_le hp.le] at hq
    have hq0 : 0 < q := h0.trans_le hq.1
    have e : ∀ s, R * (T i + b i * (s - meanPressure p i)) / s = R * (a + b i * s) / s :=
      fun s => by rw [ha]; ring
    simp only [e]
    rw [integral_linear hq0 hb, Real.log_div hb.ne' hq0.ne']
    ring
  have hlog : IntervalIntegrable (fun q => R * a * Real.log q) MeasureTheory.volume
      (p i) (p (i + 1)) := intervalIntegral.intervalIntegrable_log'.const_mul _
  have hid : IntervalIntegrable (fun q => R * b i * q) MeasureTheory.volume
      (p i) (p (i + 1)) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [eq_div_iff hd, intervalIntegral.integral_congr inner,
    intervalIntegral.integral_sub intervalIntegrable_const (hlog.add hid),
    intervalIntegral.integral_add hlog hid, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_log, integral_id,
    intervalIntegral.integral_const, smul_eq_mul, linearOffset, sub_mul, div_mul_cancel₀ _ hd,
    linearThickness, Real.log_div hb.ne' h0.ne', ← ha]
  have hT : T i = a + b i * meanPressure p i := by rw [ha]; ring
  rw [hT, meanPressure, diff]
  ring

/-- The mean over a layer of a temperature linear in pressure is its value at the middle. So `T i`
is the mean of the assumed profile, and a linear profile has layer means `a + c * meanPressure`. -/
theorem mean_linear (hp : p i ≠ p (i + 1)) (a c : ℝ) :
    (∫ q in p i..p (i + 1), a + c * q) / diff p i = a + c * meanPressure p i := by
  have hd : diff p i ≠ 0 := sub_ne_zero.2 hp.symm
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, div_eq_iff hd, meanPressure,
    diff]
  ring

end Meaning

/-- **N1, column energy identity**, for any slopes `b`. The form is that of
`column_energy_identity`, and it concerns stored energy only.

The proof uses only how `linearOffset` is built from `linearThickness`, whatever the thickness is.
What gives the identity its meaning is `linearOffset_eq_mean`: that offset is the true layer mean. -/
theorem linear_column_energy_identity (hp : ∀ i < n, p i < p (i + 1)) :
    ∑ i ∈ range n, linearLayer n R phis p T b i * diff p i + linearHalf n R phis p T b 0 * p 0
      = phis * p n + ∑ i ∈ range n, R * T i * diff p i := by
  have key := sum_layerGeopotential_mul_diff n 1 phis (fun _ => 1) (linearThickness R p T b)
    (linearOffset R p T b) p
  simp only [layerGeopotential, halfGeopotential, one_mul, mul_one] at key
  simp only [linearLayer, linearHalf]
  rw [key, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hd : diff p i ≠ 0 := (sub_pos.2 (hp i (mem_range.1 hi))).ne'
  rw [linearOffset]
  field_simp
  ring

section Accuracy

theorem meanPressure_lt (hp : ∀ i < n, p i < p (i + 1)) {i j : ℕ} (hij : i < j) (hj : j < n) :
    meanPressure p i < meanPressure p j := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h₁ := hp i (by omega)
    have h₂ := hp (i + 1) hj
    simp only [meanPressure]
    linarith
  | succ j _ ih =>
    have h := ih (by omega)
    have h₁ := hp j (by omega)
    have h₂ := hp (j + 1) hj
    simp only [meanPressure] at *
    linarith

/-- With at least two layers, `neighbourSlope` recovers the slope of a linear profile. -/
theorem neighbourSlope_of_linear (hn : 2 ≤ n) (hp : ∀ i < n, p i < p (i + 1)) {a c : ℝ}
    (hT : ∀ i < n, T i = a + c * meanPressure p i) (hi : i < n) :
    neighbourSlope n p T i = c := by
  have hlt : above i < below n i := by unfold above below; omega
  have hb : below n i < n := by unfold below; omega
  have := meanPressure_lt hp hlt hb
  rw [neighbourSlope, hT _ hb, hT _ (hlt.trans hb), div_eq_iff (by linarith)]
  ring

/-- Exact geopotential difference over the layers `k, ..., n - 1` for temperature `a + c q`. -/
theorem sum_exact (h0 : 0 < p k) (hp : ∀ i < n, p i < p (i + 1)) (hk : k ≤ n) (a c : ℝ) :
    ∑ j ∈ Ico k n, R * (a * Real.log (p (j + 1) / p j) + c * diff p j)
      = ∫ q in p k..p n, R * (a + c * q) / q := by
  have hpos : ∀ j, k ≤ j → j ≤ n → 0 < p j := fun j hkj hj =>
    h0.trans_le (pressure_le_of_le hp hkj hj)
  rw [integral_linear h0 (hpos n hk le_rfl), ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h₁ : ∑ j ∈ Ico k n, Real.log (p (j + 1) / p j) = Real.log (p n / p k) := by
    rw [Real.log_div (hpos n hk le_rfl).ne' h0.ne', ← sum_Ico_sub (fun j => Real.log (p j)) hk]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_Ico.1 hj
    rw [Real.log_div (hpos _ (by omega) (by omega)).ne' (hpos _ hj.1 hj.2.le).ne']
  have h₂ : ∑ j ∈ Ico k n, diff p j = p n - p k := sum_Ico_sub p hk
  rw [h₁, h₂]

/-- **N2, the new scheme.** If temperature is `a + c q` at pressure `q`, and `T` holds its layer
means, every half level with positive pressure is exact. -/
theorem linearHalf_exact (hn : 2 ≤ n) (h0 : 0 < p k) (hp : ∀ i < n, p i < p (i + 1))
    (hk : k ≤ n) {a c : ℝ} (hT : ∀ i < n, T i = a + c * meanPressure p i) :
    linearHalf n R phis p T (neighbourSlope n p T) k
      = phis + ∫ q in p k..p n, R * (a + c * q) / q := by
  rw [linearHalf, ← sum_exact h0 hp hk]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj := (mem_Ico.1 hj).2
  rw [linearThickness, neighbourSlope_of_linear hn hp hT hj, hT j hj]
  ring

/-- The error that a layer with constant temperature makes, per unit of `R c`. -/
theorem layer_error_pos (h0 : 0 < p i) (hp : p i < p (i + 1)) :
    0 < meanPressure p i * Real.log (p (i + 1) / p i) - diff p i := by
  have hb := h0.trans hp
  set z := (p (i + 1) - p i) / (p (i + 1) + p i) with hz
  have hz0 : 0 < z := div_pos (sub_pos.2 hp) (by positivity)
  have hz1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; linarith
  have hr : (1 + z) / (1 - z) = p (i + 1) / p i := by
    rw [hz]
    have h₁ : p (i + 1) + p i ≠ 0 := by positivity
    have h₂ : 1 - (p (i + 1) - p i) / (p (i + 1) + p i) = 2 * p i / (p (i + 1) + p i) := by
      field_simp
      ring
    have h₃ : 1 + (p (i + 1) - p i) / (p (i + 1) + p i) = 2 * p (i + 1) / (p (i + 1) + p i) := by
      field_simp
      ring
    rw [h₂, h₃, div_div_div_cancel_right₀ h₁, mul_div_mul_left _ _ two_ne_zero]
  have h := Real.sum_range_le_log_div hz0.le hz1 2
  rw [hr] at h
  norm_num [sum_range_succ] at h
  have hz3 : 0 < z ^ 3 / 3 := by positivity
  have hlog : 2 * z < Real.log (p (i + 1) / p i) := by linarith
  have hm : 0 < meanPressure p i := by unfold meanPressure; positivity
  have e : meanPressure p i * (2 * z) = diff p i := by
    rw [hz, meanPressure, diff]
    field_simp
    ring
  linarith [mul_lt_mul_of_pos_left hlog hm]

/-- **N2, the OpenIFS scheme**, below the special top layer, for the same temperatures. -/
theorem constant_error {toppres : ℝ} (h0 : 0 < p k) (hp : ∀ i < n, p i < p (i + 1))
    (hk : k ≤ n) (hs : ¬ IsSpecialTop toppres p k) {a c : ℝ}
    (hT : ∀ i < n, T i = a + c * meanPressure p i) :
    halfGeopotential n R phis T (delta toppres p) k
        - (phis + ∫ q in p k..p n, R * (a + c * q) / q)
      = R * c * ∑ j ∈ Ico k n, (meanPressure p j * Real.log (p (j + 1) / p j) - diff p j) := by
  rw [halfGeopotential, ← sum_exact h0 hp hk, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Ico.1 hj
  have hsj : ¬ IsSpecialTop toppres p j := fun h => hs ⟨by have := h.1; omega, h.2⟩
  rw [delta_of_not_special hsj, hT j hj.2]
  ring

/-- **N2, the OpenIFS scheme.** If temperature is linear in pressure and not constant, the error is
not zero at any half level above the surface that has positive pressure and is outside the special
top layer. -/
theorem constant_error_ne_zero {toppres : ℝ} (h0 : 0 < p k) (hp : ∀ i < n, p i < p (i + 1))
    (hk : k < n) (hs : ¬ IsSpecialTop toppres p k) {a c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0)
    (hT : ∀ i < n, T i = a + c * meanPressure p i) :
    halfGeopotential n R phis T (delta toppres p) k
      ≠ phis + ∫ q in p k..p n, R * (a + c * q) / q := by
  rw [← sub_ne_zero, constant_error h0 hp hk.le hs hT]
  refine mul_ne_zero (mul_ne_zero hR hc) (sum_pos (fun j hj => ?_) (nonempty_Ico.2 hk)).ne'
  have hj := mem_Ico.1 hj
  exact layer_error_pos (h0.trans_le (pressure_le_of_le hp hj.1 hj.2.le)) (hp j hj.2)

end Accuracy

section Transpose

/-- The part of the vertical-motion term that comes from the slope of layer `i`. -/
noncomputable def slopeTerm (n : ℕ) (p D : ℕ → ℝ) (i : ℕ) : ℝ :=
  (diff p i - meanPressure p i * Real.log (p (i + 1) / p i))
    * (∑ j ∈ range i, D j - p i / diff p i * D i)
    / (meanPressure p (below n i) - meanPressure p (above i))

/-- **N3, energy conversion for the new scheme.** Compare `sum_layerGeopotential_mul` (D4). The
first bracket is the one OpenIFS uses. The second sum is the change: layer `l` receives the slope
term of every layer that has `l` below it, minus that of every layer that has `l` above it. -/
theorem sum_linearLayer_mul (hp : ∀ i < n, p i < p (i + 1)) (D : ℕ → ℝ) :
    ∑ i ∈ range n, linearLayer n R phis p T (neighbourSlope n p T) i * D i
      = phis * ∑ i ∈ range n, D i
        + ∑ l ∈ range n, R * T l *
          ((Real.log (p (l + 1) / p l) * ∑ j ∈ range l, D j
              + (1 - p l / diff p l * Real.log (p (l + 1) / p l)) * D l)
            + ∑ i ∈ range n, ((if below n i = l then slopeTerm n p D i else 0)
                - if above i = l then slopeTerm n p D i else 0)) := by
  set b := neighbourSlope n p T
  have key := sum_layerGeopotential_mul n 1 phis (fun _ => 1) (linearThickness R p T b)
    (linearOffset R p T b) D
  simp only [layerGeopotential, halfGeopotential, one_mul, mul_one] at key
  simp only [linearLayer, linearHalf]
  rw [key]
  congr 1
  -- Move the slope terms from the layers they use to the layer they come from.
  have swap : ∑ l ∈ range n, R * T l * ∑ i ∈ range n,
      ((if below n i = l then slopeTerm n p D i else 0)
        - if above i = l then slopeTerm n p D i else 0)
      = ∑ i ∈ range n, R * (T (below n i) - T (above i)) * slopeTerm n p D i := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have hb : below n i ∈ range n := by simp only [below, mem_range]; omega
    have ha : above i ∈ range n := by simp only [above, mem_range]; omega
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, ite_eq_left hb, ite_eq_left ha]
    ring
  simp only [mul_add, sum_add_distrib] at swap ⊢
  rw [swap, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hd : diff p i ≠ 0 := (sub_pos.2 (hp i (mem_range.1 hi))).ne'
  have hs : (T (below n i) - T (above i)) * slopeTerm n p D i
      = b i * ((diff p i - meanPressure p i * Real.log (p (i + 1) / p i))
        * (∑ j ∈ range i, D j - p i / diff p i * D i)) := by
    simp only [slopeTerm, b, neighbourSlope]
    ring
  rw [mul_assoc R (T (below n i) - T (above i)), hs, linearOffset, linearThickness]
  field_simp
  ring

end Transpose

end Bjerknes.Column

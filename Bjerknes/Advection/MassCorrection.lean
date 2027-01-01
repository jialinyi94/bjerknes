module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mass correction after advection

Interpolation at departure points does not keep the total mass of air or water (`BjerknesTest/MassCorrection.lean` has
an example). Immediately after advection OpenIFS therefore corrects the totals (`arpifs/control/`, CY48R1.1; *IFS
Documentation – Cy48r1, Part III*, 3.2.6).

`PFIXER` multiplies surface pressure by one number. `QMFIXER` corrects water vapour, cloud water and precipitation with
the method of Bermejo and Conde (2002): it changes a value more where the cubic and the linear interpolation differ
more, and only in the direction of the linear one. A limiter then keeps the values in the range of the eight points
around the departure point.

* `scalePressure_total`, `scalePressure_pos`: **the mean surface pressure is restored exactly** and stays positive.
* `scalePressure_transform`: the spectral transform that follows keeps the factor: the relative change that it makes in
  the mean is the same with and without the correction. It need not be zero.
* `waterAbove_total`: the totals of water are sums over columns of what `GPPWC` computes.
* `corrected_total`: **without the limiter the total of water is restored exactly**, unless the total of the weights is
  below 1e-25.
* `correction_minimal`: among all corrections with this total that change nothing where the weight is zero, it is the
  smallest one in a norm that depends on the weights.
* `fixWater_mem`: the limiter keeps the range.
* `fixWater_total`: it can lose a part of the correction, but for values that are not negative it **never makes the
  error larger than before or of opposite sign**.

The total of water before advection uses the surface pressure before it, and the total afterwards the corrected surface
pressure. Both are plain sums over the layers, not the finite-element integral of the dynamics.
-/

@[expose] public section

namespace Bjerknes.Advection

open Finset

variable {ι : Type*} [Fintype ι]

/-- The global total of `q`, where `m` is the mass of air that each value stands for, or the share of the area. -/
def total {K : Type*} [Field K] (m q : ι → K) : K := ∑ i, m i * q i

/-- `GPPWC`: the mass of water per area above the half level `k`. The layer masses are pressure differences divided by
gravity `g`. -/
def waterAbove {K : Type*} [Field K] (g : K) (p q : ℕ → K) : ℕ → K
  | 0 => 0
  | k + 1 => waterAbove g p q k + q (k + 1) * (p (k + 1) - p k) * (1 / g)

/-- `PFIXER` with its default options: surface pressure `p` after advection, for the pressure `p₀` before. -/
def scalePressure {K : Type*} [Field K] (a p₀ p : ι → K) (i : ι) : K := total a p₀ / total a p * p i

section Water

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZSCALE` in `QMFIXER`: the change of the total, `d`, but not smaller than `small` in absolute value. The program has
1e-8 for `small` in double precision. -/
def scaleOf (small d : K) : K := if 0 ≤ d then max d small else min d (-small)

/-- The weight of a value `q` whose linear interpolation is `l`, with the defaults `NOPTMFBC = 3` and `BETAMFBC = 1`.
The factor `s` is the mass of air in the grid box times gravity. The factor `q` is not in the formula of the
documentation. -/
def correctionWeight (small d : K) (s q l : ι → K) (i : ι) : K :=
  if 1 / 10 ^ 25 < (q i - l i) / scaleOf small d then (q i - l i) / scaleOf small d * |s i| * q i else 0

/-- The change of a value, for weights `w` and a change `d` of the total. -/
def increment (d : K) (m w : ι → K) (i : ι) : K := -(d / max (total m w) (1 / 10 ^ 25)) * w i

/-- The limiter of `QMFIXER`: it acts only if the correction has moved the value out of the range. -/
def limitIncrement (lo hi q inc : K) : K :=
  if q + inc < lo ∧ inc < 0 then lo else if hi < q + inc ∧ 0 < inc then hi else q + inc

/-- `QMFIXER` with its default options, for totals `M₀` before and `total m q` after advection. The mass of air in the
grid box is `m`. -/
def fixWater (small M₀ : K) (m s q l lo hi : ι → K) (i : ι) : K :=
  let d := total m q - M₀
  limitIncrement (lo i) (hi i) (q i) (increment d m (correctionWeight small d s q l) i)

end Water

theorem waterAbove_eq (g : ℝ) (p q : ℕ → ℝ) (k : ℕ) :
    waterAbove g p q k = ∑ j ∈ range k, q (j + 1) * (p (j + 1) - p j) / g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [waterAbove, ih, sum_range_succ]; ring

/-- **The total of water is the sum over the columns `i` of their water**, with the area `a i`. -/
theorem waterAbove_total (g : ℝ) (a : ι → ℝ) (p q : ι → ℕ → ℝ) (n : ℕ) :
    total a (fun i => waterAbove g (p i) (q i) n)
      = total (fun x : ι × Fin n => a x.1 * (p x.1 (x.2 + 1) - p x.1 x.2) / g) fun x => q x.1 (x.2 + 1) := by
  rw [total, total, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [waterAbove_eq, mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => a i * (q i (j + 1) * (p i (j + 1) - p i j) / g))]
  exact sum_congr rfl fun j _ => by ring

theorem total_mul (c : ℝ) (m q : ι → ℝ) : total m (fun i => c * q i) = c * total m q := by
  simp only [total, mul_sum, mul_left_comm]

theorem total_add (m q r : ι → ℝ) : total m (fun i => q i + r i) = total m q + total m r := by
  simp only [total, mul_add, sum_add_distrib]

/-- **The mean surface pressure is restored exactly.** -/
theorem scalePressure_total {a p₀ p : ι → ℝ} (h : total a p ≠ 0) : total a (scalePressure a p₀ p) = total a p₀ := by
  unfold scalePressure
  rw [total_mul, div_mul_cancel₀ _ h]

theorem scalePressure_pos [Nonempty ι] {a p₀ p : ι → ℝ} (ha : ∀ i, 0 < a i) (h₀ : ∀ i, 0 < p₀ i) (h : ∀ i, 0 < p i)
    (i : ι) : 0 < scalePressure a p₀ p i :=
  mul_pos (div_pos (sum_pos (fun i _ => mul_pos (ha i) (h₀ i)) univ_nonempty)
    (sum_pos (fun i _ => mul_pos (ha i) (h i)) univ_nonempty)) (h i)

/-- The steps that follow in spectral space change `log p` by a linear map `S`, which we assume to keep constants, and
add a term `b` that does not depend on the correction, such as that of the semi-implicit solver. **They change the mean
pressure by the same factor as without correction.** -/
theorem scalePressure_transform [Nonempty ι] {a p₀ p : ι → ℝ} (ha : ∀ i, 0 < a i) (h₀ : ∀ i, 0 < p₀ i)
    (h : ∀ i, 0 < p i) (S : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hS : S 1 = 1) (b : ι → ℝ) :
    total a (fun i => Real.exp (S (fun j => Real.log (scalePressure a p₀ p j)) i + b i)) / total a p₀
      = total a (fun i => Real.exp (S (fun j => Real.log (p j)) i + b i)) / total a p := by
  have t₀ : 0 < total a p₀ := sum_pos (fun i _ => mul_pos (ha i) (h₀ i)) univ_nonempty
  have t : 0 < total a p := sum_pos (fun i _ => mul_pos (ha i) (h i)) univ_nonempty
  have c := div_pos t₀ t
  have e : (fun j => Real.log (scalePressure a p₀ p j))
      = Real.log (total a p₀ / total a p) • (1 : ι → ℝ) + fun j => Real.log (p j) := by
    funext j
    simp [scalePressure, Real.log_mul c.ne' (h j).ne']
  simp only [e, map_add, map_smul, hS, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_assoc]
  simp only [Real.exp_add _ (_ + _), Real.exp_log c]
  rw [total_mul]
  field_simp

/-- **Without the limiter the total is restored exactly**, if the total of the weights is not too small. -/
theorem corrected_total {m q w : ι → ℝ} {M₀ : ℝ} (hw : 1 / 10 ^ 25 ≤ total m w) :
    total m (fun i => q i + increment (total m q - M₀) m w i) = M₀ := by
  have p : 0 < total m w := lt_of_lt_of_le (by positivity) hw
  rw [total_add]
  unfold increment
  rw [total_mul, max_eq_left hw]
  field_simp
  ring

/-- **The correction is the smallest one** with the same total that changes nothing where the weight is zero. Changes
are measured by the sum of their squares, divided by the weights. So this is a statement about the chosen weights. -/
theorem correction_minimal {m w c : ι → ℝ} {d : ℝ} (hm : ∀ i, 0 ≤ m i) (hw0 : ∀ i, 0 ≤ w i)
    (hw : 1 / 10 ^ 25 ≤ total m w) (hc : ∀ i, w i = 0 → c i = 0) (ht : total m c = -d) :
    ∑ i, m i * (increment d m w i ^ 2 / w i) ≤ ∑ i, m i * (c i ^ 2 / w i) := by
  have p : 0 < total m w := lt_of_lt_of_le (by positivity) hw
  have e : ∑ i, m i * (increment d m w i ^ 2 / w i) = d ^ 2 / total m w := by
    have : ∀ i, m i * (increment d m w i ^ 2 / w i) = (d / total m w) ^ 2 * (m i * w i) := fun i => by
      rw [increment, max_eq_left hw]
      rcases eq_or_ne (w i) 0 with h | h
      · simp [h]
      · field_simp
    simp only [this]
    rw [← mul_sum, show ∑ i, m i * w i = total m w from rfl]
    field_simp
  rw [e, div_le_iff₀ p, ← neg_sq, ← ht]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => mul_nonneg (hm i) (div_nonneg (sq_nonneg _) (hw0 i)))
    (fun i _ => mul_nonneg (hm i) (hw0 i)) fun i _ => le_of_eq ?_
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h, hc i h]
  · field_simp

/-- For a value in the range, the limiter is the one of the documentation. -/
theorem limitIncrement_eq {lo hi q : ℝ} (h : q ∈ Set.Icc lo hi) (inc : ℝ) :
    limitIncrement lo hi q inc = max lo (min hi (q + inc)) := by
  obtain ⟨h1, h2⟩ := h
  rw [limitIncrement]
  split_ifs with a b
  · rw [min_eq_right (by linarith), max_eq_left a.1.le]
  · rw [min_eq_left b.1.le, max_eq_right (h1.trans h2)]
  · have a' : lo ≤ q + inc := by by_contra! c; exact a ⟨c, by linarith⟩
    have b' : q + inc ≤ hi := by by_contra! c; exact b ⟨c, by linarith⟩
    rw [min_eq_right b', max_eq_right a']

/-- **The limiter keeps the range.** -/
theorem limitIncrement_mem {lo hi q : ℝ} (h : q ∈ Set.Icc lo hi) (inc : ℝ) :
    limitIncrement lo hi q inc ∈ Set.Icc lo hi := by
  rw [limitIncrement_eq h]
  exact ⟨le_max_left _ _, max_le (h.1.trans h.2) (min_le_left _ _)⟩

/-- The limited value lies between the value before and after the correction. -/
theorem limitIncrement_uIcc {lo hi q : ℝ} (h : q ∈ Set.Icc lo hi) (inc : ℝ) :
    limitIncrement lo hi q inc ∈ Set.uIcc q (q + inc) := by
  obtain ⟨h1, h2⟩ := h
  rw [limitIncrement]
  split_ifs with a b
  · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨a.1.le, h1⟩
  · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h2, b.1.le⟩
  · exact Set.right_mem_uIcc

omit [Fintype ι] in
theorem correctionWeight_nonneg (small d : ℝ) (s l : ι → ℝ) {q : ι → ℝ} {i : ι} (hq : 0 ≤ q i) :
    0 ≤ correctionWeight small d s q l i := by
  rw [correctionWeight]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (lt_trans (by positivity) h).le (abs_nonneg _)) hq
  · exact le_rfl

theorem fixWater_mem {lo hi q : ι → ℝ} (h : ∀ i, q i ∈ Set.Icc (lo i) (hi i)) (small M₀ : ℝ) (m s l : ι → ℝ) (i : ι) :
    fixWater small M₀ m s q l lo hi i ∈ Set.Icc (lo i) (hi i) :=
  limitIncrement_mem (h i) _

/-- **The correction never makes the error of the total larger, nor changes its sign.** The new total lies between the
old one, `M₀`, and the one after advection. Values after advection must be in the range of the limiter, as they are
after `LAITRIQM3D` and after `LAITRI_WENO` with both limiters. They must not be negative, because the weight contains
the value as a factor; the limiters ensure this if no value was negative before. -/
theorem fixWater_total {lo hi q m s l : ι → ℝ} {small M₀ : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i, q i ∈ Set.Icc (lo i) (hi i)) :
    total m (fixWater small M₀ m s q l lo hi) ∈ Set.uIcc M₀ (total m q) := by
  set d := total m q - M₀ with hd
  set w := correctionWeight small d s q l with hw
  have w0 : ∀ i, 0 ≤ w i := fun i => correctionWeight_nonneg small d s l (hq i)
  have t0 : 0 ≤ total m w := sum_nonneg fun i _ => mul_nonneg (hm i) (w0 i)
  set D := max (total m w) (1 / 10 ^ 25) with hD
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have frac : total m w / D ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one D0).2 (le_max_left _ _)⟩
  have whole : total m (fun i => q i + increment d m w i) = total m q - total m w / D * d := by
    rw [total_add]
    unfold increment
    rw [total_mul]
    ring
  have mem i := limitIncrement_uIcc (h i) (increment d m w i)
  have sign i : increment d m w i = -(d * (w i / D)) := by rw [increment]; ring
  have wD i : 0 ≤ w i / D := div_nonneg (w0 i) D0.le
  rcases le_total 0 d with p | p
  · have mem' i : limitIncrement (lo i) (hi i) (q i) (increment d m w i) ∈ Set.Icc (q i + increment d m w i) (q i) := by
      rw [← Set.uIcc_of_ge]
      · exact mem i
      · rw [sign]; linarith [mul_nonneg p (wD i)]
    rw [Set.uIcc_of_le (by linarith)]
    constructor
    · refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mem' i).1 (hm i))
      change M₀ ≤ total m fun i => q i + increment d m w i
      rw [whole]; nlinarith [frac.2]
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mem' i).2 (hm i)
  · have mem' i : limitIncrement (lo i) (hi i) (q i) (increment d m w i) ∈ Set.Icc (q i) (q i + increment d m w i) := by
      rw [← Set.uIcc_of_le]
      · exact mem i
      · rw [sign]; nlinarith [mul_nonneg (neg_nonneg.2 p) (wD i)]
    rw [Set.uIcc_of_ge (by linarith)]
    constructor
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mem' i).1 (hm i)
    · refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mem' i).2 (hm i)) ?_
      change (total m fun i => q i + increment d m w i) ≤ M₀
      rw [whole]; nlinarith [frac.2]

end Bjerknes.Advection

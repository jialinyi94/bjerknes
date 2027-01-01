module

public import Bjerknes.Advection.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Vertical weights: linear near the top and the bottom, and the filter for temperature

`LASCAW_VINTW` computes the vertical weights from tables that `SUVSLETA` sets up (`arpifs/interpol/`, CY48R1.1).

By default temperature has a second set of weights, which damp noise in the stratosphere (`LSLVF`; Part III, 3.2.5). The
filter acts where the model levels are levels of constant pressure. It multiplies three weights by a matrix.

* `weightedValue_filterWeights`: this is **the same as smoothing the two inner values first**. To each it adds a
  multiple of the second divided difference of the values around it.
* `smooth_linear`: constants and linear fields are not changed.
* `smooth_mem`: smoothing makes **no new extremes** before interpolation, if the strength is at most the ratio of
  neighbouring layer distances. The strength is at most 1/100 (`levelStrength_mem`).
* `verticalWeight_linear`: with cubic or linear weights, linear fields are reproduced.
-/

@[expose] public section

namespace Bjerknes.Advection

/-- `VSLVF` of `SUVSLETA` times three weights. The strength `e` is `levelStrength` at the first of the four
levels. -/
def filterWeights {K : Type*} [Field K] (x : Fin 4 → K) (e : K) (w : Fin 3 → K) : Fin 3 → K :=
  let d := x 1 - x 2
  ![(1 - e * d / (x 0 - x 1)) * w 0 + e * d / (x 1 - x 3) * w 1,
    e * d / (x 0 - x 2) * w 0 + (1 - e * d / (x 2 - x 3)) * w 1,
    e * (d * d) / ((x 1 - x 3) * (x 2 - x 3)) * w 1 + w 2]

/-- The second divided difference of three values. -/
noncomputable def secondDifference (x₀ x₁ x₂ f₀ f₁ f₂ : ℝ) : ℝ :=
  f₀ / ((x₀ - x₁) * (x₀ - x₂)) + f₁ / ((x₁ - x₀) * (x₁ - x₂)) + f₂ / ((x₂ - x₀) * (x₂ - x₁))

/-- The values that the filtered weights interpolate. -/
noncomputable def smooth (x : Fin 4 → ℝ) (e : ℝ) (f : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![f 0, f 1 + e * (x 1 - x 2) ^ 2 * secondDifference (x 0) (x 1) (x 2) (f 0) (f 1) (f 2),
    f 2 + e * (x 1 - x 2) ^ 2 * secondDifference (x 1) (x 2) (x 3) (f 1) (f 2) (f 3), f 3]

variable {x : Fin 4 → ℝ}

/-- **Filtered weights interpolate smoothed values.** -/
theorem weightedValue_filterWeights (hx : Function.Injective x) (e : ℝ) (w : Fin 3 → ℝ) (f : Fin 4 → ℝ) :
    weightedValue (filterWeights x e w) f = weightedValue w (smooth x e f) := by
  have h (i j : Fin 4) (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
  have h10 := h 1 0 (by decide); have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide); have h31 := h 3 1 (by decide); have h32 := h 3 2 (by decide)
  have a : (x 1 - x 2) ^ 2 * secondDifference (x 0) (x 1) (x 2) (f 0) (f 1) (f 2)
      = -((x 1 - x 2) / (x 0 - x 1)) * (f 1 - f 0) + (x 1 - x 2) / (x 0 - x 2) * (f 2 - f 0) := by
    rw [secondDifference]; field_simp; ring
  have b : (x 1 - x 2) ^ 2 * secondDifference (x 1) (x 2) (x 3) (f 1) (f 2) (f 3)
      = (x 1 - x 2) / (x 1 - x 3) * (f 1 - f 0) - (x 1 - x 2) / (x 2 - x 3) * (f 2 - f 0)
        + (x 1 - x 2) * (x 1 - x 2) / ((x 1 - x 3) * (x 2 - x 3)) * (f 3 - f 0) := by
    rw [secondDifference]; field_simp; ring
  simp only [weightedValue, filterWeights, smooth, Matrix.cons_val, mul_assoc e]
  rw [a, b]
  ring

/-- **Fields that are linear in the vertical coordinate, and so constants, are not changed.** -/
theorem smooth_linear (hx : Function.Injective x) (e a b : ℝ) :
    smooth x e (fun i => a + b * x i) = fun i => a + b * x i := by
  have h (i j : Fin 4) (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  have zero (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      secondDifference (x i) (x j) (x k) (a + b * x i) (a + b * x j) (a + b * x k) = 0 := by
    have h1 := h i j hij; have h2 := h i k hik; have h3 := h j k hjk
    have h4 := h j i hij.symm; have h5 := h k i hik.symm; have h6 := h k j hjk.symm
    rw [secondDifference]
    field_simp
    ring
  funext i
  fin_cases i <;> simp [smooth, zero 0 1 2 (by decide) (by decide) (by decide),
    zero 1 2 3 (by decide) (by decide) (by decide)]

/-- **The filter makes no new extremes before interpolation**, if its strength is at most the ratio of the outer
distances to the middle one. -/
theorem smooth_mem (hx : StrictMono x) {e : ℝ} (he : 0 ≤ e) (h1 : e * (x 2 - x 1) ≤ x 1 - x 0)
    (h2 : e * (x 2 - x 1) ≤ x 3 - x 2) {f : Fin 4 → ℝ} {lo hi : ℝ} (hf : ∀ i, f i ∈ Set.Icc lo hi) (i : Fin 4) :
    smooth x e f i ∈ Set.Icc lo hi := by
  have p01 : 0 < x 1 - x 0 := sub_pos.2 (hx (by decide))
  have p12 : 0 < x 2 - x 1 := sub_pos.2 (hx (by decide))
  have p23 : 0 < x 3 - x 2 := sub_pos.2 (hx (by decide))
  have mean {a b c u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (hu : u ∈ Set.Icc lo hi)
      (hv : v ∈ Set.Icc lo hi) (hw : w ∈ Set.Icc lo hi) : a * u + b * v + c * w ∈ Set.Icc lo hi := by
    have h1 := mul_le_mul_of_nonneg_left hu.1 ha; have h2 := mul_le_mul_of_nonneg_left hv.1 hb
    have h3 := mul_le_mul_of_nonneg_left hw.1 hc; have h4 := mul_le_mul_of_nonneg_left hu.2 ha
    have h5 := mul_le_mul_of_nonneg_left hv.2 hb; have h6 := mul_le_mul_of_nonneg_left hw.2 hc
    have h7 : lo = a * lo + b * lo + c * lo := by rw [← add_mul, ← add_mul, h, one_mul]
    have h8 : hi = a * hi + b * hi + c * hi := by rw [← add_mul, ← add_mul, h, one_mul]
    constructor <;> linarith
  -- With `p`, `q` the distances between three points and `d` the middle distance.
  have step {u v w p q : ℝ} (hp : 0 < p) (hq : 0 < q) (d s : ℝ) (hs : 0 ≤ s) (hd : s * d ^ 2 ≤ p * q)
      (hu : u ∈ Set.Icc lo hi) (hv : v ∈ Set.Icc lo hi) (hw : w ∈ Set.Icc lo hi) :
      s * d ^ 2 / (p * (p + q)) * u + (1 - s * d ^ 2 / (p * q)) * v + s * d ^ 2 / (q * (p + q)) * w
        ∈ Set.Icc lo hi := by
    refine mean (by positivity) (sub_nonneg.2 ((div_le_one (by positivity)).2 hd)) (by positivity) ?_ hu hv hw
    field_simp
    ring
  have n {a b : ℝ} (h : 0 < b - a) : a - b ≠ 0 := by linarith
  have n01 := n p01; have n12 := n p12; have n23 := n p23
  have n02 : x 0 - x 2 ≠ 0 := by linarith
  have n13 : x 1 - x 3 ≠ 0 := by linarith
  have q01 := p01.ne'; have q12 := p12.ne'; have q23 := p23.ne'
  have q02 : x 2 - x 0 ≠ 0 := by linarith
  have q13 : x 3 - x 1 ≠ 0 := by linarith
  fin_cases i
  · exact hf 0
  · convert step p01 p12 (x 2 - x 1) e he (by nlinarith) (hf 0) (hf 1) (hf 2) using 1
    have s : x 1 - x 0 + (x 2 - x 1) = x 2 - x 0 := by ring
    simp only [smooth, secondDifference, s, Fin.mk_one, Matrix.cons_val]
    field_simp
    ring
  · convert step p12 p23 (x 2 - x 1) e he (by nlinarith) (hf 1) (hf 2) (hf 3) using 1
    have s : x 2 - x 1 + (x 3 - x 2) = x 3 - x 1 := by ring
    simp only [smooth, secondDifference, s, Fin.reduceFinMk, Matrix.cons_val]
    field_simp
    ring
  · exact hf 3

/-- `ZSLVFEPS_MASK`: the strength at a level with standard pressure `p`, in pascals. -/
noncomputable def filterStrength (p : ℝ) : ℝ :=
  0.005 * (0.1 + (1 - 0.1) * 1 / (1 + Real.exp ((1 - p) / 300) / 0.0001))

/-- The strength at one half level is between 1/2000 and 1/200. -/
theorem filterStrength_mem (p : ℝ) : filterStrength p ∈ Set.Icc 0.0005 0.005 := by
  have h := Real.exp_pos ((1 - p) / 300)
  have h1 : 0 < (1 - 0.1 : ℝ) * 1 / (1 + Real.exp ((1 - p) / 300) / 0.0001) := by positivity
  have h2 : (1 - 0.1 : ℝ) * 1 / (1 + Real.exp ((1 - p) / 300) / 0.0001) ≤ 1 - 0.1 := by
    rw [mul_one]
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
  constructor <;> rw [filterStrength] <;> linarith

open Classical in
/-- `ZP_LEV_H`: one if the half levels from the top down to `k` are levels of constant pressure, so that `B` is zero. -/
noncomputable def flat (B : ℕ → ℝ) (k : ℕ) : ℝ := if ∀ i ≤ k, B i = 0 then 1 else 0

/-- The strength of the filter for four levels that start at `l ≥ 1`, with `p` the standard pressure. -/
noncomputable def levelStrength (B p : ℕ → ℝ) (l : ℕ) : ℝ := filterStrength (p l) * (flat B (l - 1) + flat B l)

theorem levelStrength_mem (B p : ℕ → ℝ) (l : ℕ) : levelStrength B p l ∈ Set.Icc 0 (1 / 100) := by
  have h := filterStrength_mem (p l)
  have f (k : ℕ) : flat B k ∈ Set.Icc 0 1 := by rw [flat]; split <;> simp
  have f1 := f (l - 1); have f2 := f l
  have h0 : 0 ≤ filterStrength (p l) := le_trans (by norm_num) h.1
  refine ⟨mul_nonneg h0 (add_nonneg f1.1 f2.1), ?_⟩
  calc filterStrength (p l) * (flat B (l - 1) + flat B l) ≤ 0.005 * 2 :=
        mul_le_mul h.2 (by linarith [f1.2, f2.2]) (add_nonneg f1.1 f2.1) (by norm_num)
    _ = 1 / 100 := by norm_num

/-- `LASCAW_VINTW` for a point between the levels `l + 1` and `l + 2` of `n`, where `eta` gives the levels. Near the top
and the bottom, where four levels do not exist, two levels are used. -/
def verticalWeight {K : Type*} [Field K] (n : ℕ) (eta : ℕ → K) (l : ℕ) (t : K) : Fin 3 → K :=
  if 1 ≤ l ∧ l + 3 ≤ n then cubicWeight (fun i => eta (l + i)) t
  else
    let d := (t - eta (l + 1)) / (eta (l + 2) - eta (l + 1))
    ![1 - d, d, 0]

/-- **At every level, fields that are linear in the vertical coordinate are reproduced.** -/
theorem verticalWeight_linear {eta : ℕ → ℝ} (hη : Function.Injective eta) (n l : ℕ) (t a b : ℝ) :
    weightedValue (verticalWeight n eta l t) (fun i => a + b * eta (l + i)) = a + b * t := by
  rw [verticalWeight]
  split
  · have h := weightedValue_cubicWeight_eval (x := fun i : Fin 4 => eta (l + i))
      (fun i j h => Fin.ext (by have := hη h; omega)) t (p := Polynomial.C a + Polynomial.C b * Polynomial.X)
      (by compute_degree!)
    simpa using h
  · have h : eta (l + 2) - eta (l + 1) ≠ 0 := sub_ne_zero.2 (hη.ne (by omega))
    simp [weightedValue]
    field_simp
    ring

end Bjerknes.Advection

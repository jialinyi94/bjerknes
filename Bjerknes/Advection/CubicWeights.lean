module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cubic interpolation weights in one direction

The semi-Lagrangian scheme interpolates fields to departure points. In one direction it takes four values and three
weights, as `f₀ + w₁ (f₁ - f₀) + w₂ (f₂ - f₀) + w₃ (f₃ - f₀)`. The default weights in latitude (`LASCAW_CLA`, with
denominators from `SUHSLMER`) and in longitude (`LASCAW_CLO`) are cubic. Those in the vertical (`LASCAW_VINTW`, with
denominators from `SUVSLETA`) are the same where there are two levels above and two below the point, and linear nearer
to the top and the bottom. (`arpifs/interpol/`, CY48R1.1.)

* `weightedValue_cubicWeight`: the result is **the value of the cubic polynomial through the four points**.
* `weightedValue_cubicWeight_eval`: so **cubic polynomials are reproduced**.
* `cubicWeight_unitSpacing`: the formulas for longitude, `FLAG1` to `FLAG3`, are the same weights for equal spacing.
* `cubicWeight_signs`: between the two inner points, the outer points have weights that are not positive. So the result
  can lie outside the range of the data, which is why the program has a limiter.

The first fact is classical; the polynomial is `Lagrange.interpolate` of Mathlib.
-/

@[expose] public section

namespace Bjerknes.Advection

open Polynomial Finset

/-- Four values and three weights, as the program combines them. The weight of `f 0` is one minus the sum. -/
def weightedValue {K : Type*} [Field K] (w : Fin 3 → K) (f : Fin 4 → K) : K :=
  f 0 + w 0 * (f 1 - f 0) + w 1 * (f 2 - f 0) + w 2 * (f 3 - f 0)

/-- The weights of the points `x 1`, `x 2`, `x 3` at `t`. The last factors are `RIPI` in latitude and `VCUICO` in the
vertical. -/
def cubicWeight {K : Type*} [Field K] (x : Fin 4 → K) (t : K) : Fin 3 → K :=
  ![(t - x 0) * (t - x 2) * (t - x 3) * (-1 / ((x 0 - x 1) * (x 1 - x 2) * (x 1 - x 3))),
    (t - x 0) * (t - x 1) * (t - x 3) * (1 / ((x 0 - x 2) * (x 1 - x 2) * (x 2 - x 3))),
    (t - x 0) * (t - x 1) * (t - x 2) * (-1 / ((x 0 - x 3) * (x 1 - x 3) * (x 2 - x 3)))]

variable {x : Fin 4 → ℝ}

/-- **The cubic polynomial through the four points.** -/
theorem weightedValue_cubicWeight (hx : Function.Injective x) (t : ℝ) (f : Fin 4 → ℝ) :
    weightedValue (cubicWeight x t) f = (Lagrange.interpolate univ x f).eval t := by
  have h (i j : Fin 4) (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
  have h10 := h 1 0 (by decide); have h20 := h 2 0 (by decide); have h30 := h 3 0 (by decide)
  have h21 := h 2 1 (by decide); have h31 := h 3 1 (by decide); have h32 := h 3 2 (by decide)
  have e0 : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  have b (i : Fin 4) : (Lagrange.basis univ x i).eval t = ∏ j ∈ univ.erase i, (x i - x j)⁻¹ * (t - x j) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, eval_prod]
  have one : ∑ i, (Lagrange.basis univ x i).eval t = 1 := by
    simpa only [coe_evalRingHom, map_sum, eval_one] using
      congrArg (evalRingHom t) (Lagrange.sum_basis (s := univ) hx.injOn univ_nonempty)
  have w1 : cubicWeight x t 0 = (Lagrange.basis univ x 1).eval t := by
    rw [b, e1]; simp [cubicWeight]; field_simp; ring
  have w2 : cubicWeight x t 1 = (Lagrange.basis univ x 2).eval t := by
    rw [b, e2]; simp [cubicWeight]; field_simp; ring
  have w3 : cubicWeight x t 2 = (Lagrange.basis univ x 3).eval t := by
    rw [b, e3]; simp [cubicWeight]; field_simp; ring
  rw [Fin.sum_univ_four] at one
  rw [weightedValue, w1, w2, w3, Lagrange.interpolate_apply, ← coe_evalRingHom, map_sum,
    Fin.sum_univ_four]
  simp only [coe_evalRingHom, eval_mul, eval_C]
  linear_combination -f 0 * one

/-- **Cubic polynomials are reproduced.** -/
theorem weightedValue_cubicWeight_eval (hx : Function.Injective x) (t : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    weightedValue (cubicWeight x t) (fun i => p.eval (x i)) = p.eval t := by
  rw [weightedValue_cubicWeight hx, ← Lagrange.eq_interpolate hx.injOn]
  exact (degree_le_natDegree.trans (Nat.cast_le.2 hp)).trans_lt (by rw [card_univ, Fintype.card_fin]; norm_num)

/-- `FLAG1`, `FLAG2` and `FLAG3` of `LASCAW_CLO`: the same weights for points one unit apart, with `d` the distance from
the second point. -/
theorem cubicWeight_unitSpacing (d : ℝ) : cubicWeight (fun i => ((i : ℕ) - 1 : ℝ)) d
    = ![(d + 1) * (d - 1) * (d - 2) / 2, -((d + 1) * d * (d - 2)) / 2, (d + 1) * d * (d - 1) / 6] := by
  funext i
  fin_cases i <;> norm_num [cubicWeight] <;> ring

private theorem cubicWeight_neg (x : Fin 4 → ℝ) (t : ℝ) : cubicWeight (fun i => -x i) (-t) = cubicWeight x t := by
  have h (a b : ℝ) : -a - -b = -(a - b) := by ring
  have k (a b c e p q r : ℝ) : -a * -b * -c * (e / (-p * -q * -r)) = a * b * c * (e / (p * q * r)) := by
    rw [show -p * -q * -r = -(p * q * r) by ring, div_neg]
    ring
  simp only [cubicWeight, h, k]

/-- The weight of the first point. -/
theorem one_sub_sum_cubicWeight (hx : Function.Injective x) (t : ℝ) : 1 - ∑ i, cubicWeight x t i
    = (t - x 1) * (t - x 2) * (t - x 3) / ((x 0 - x 1) * (x 0 - x 2) * (x 0 - x 3)) := by
  have h (i j : Fin 4) (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
  rw [Fin.sum_univ_three]
  simp only [cubicWeight, Matrix.cons_val]
  field_simp
  ring

/-- **Signs of the weights** between the two inner points: not negative for these, and not positive for the outer
points. So the cubic value can lie outside the range of the data. -/
theorem cubicWeight_signs (hx : StrictMono x ∨ StrictAnti x) {t : ℝ} (ht : t ∈ Set.uIcc (x 1) (x 2)) :
    0 ≤ cubicWeight x t 0 ∧ 0 ≤ cubicWeight x t 1 ∧ cubicWeight x t 2 ≤ 0 ∧ 1 - ∑ i, cubicWeight x t i ≤ 0 := by
  have mono {x : Fin 4 → ℝ} (hx : StrictMono x) {t : ℝ} (h1 : x 1 ≤ t) (h2 : t ≤ x 2) :
      0 ≤ cubicWeight x t 0 ∧ 0 ≤ cubicWeight x t 1 ∧ cubicWeight x t 2 ≤ 0 ∧ 1 - ∑ i, cubicWeight x t i ≤ 0 := by
    have h01 : x 0 < x 1 := hx (by decide)
    have h12 : x 1 < x 2 := hx (by decide)
    have h23 : x 2 < x 3 := hx (by decide)
    have a0 : 0 ≤ t - x 0 := by linarith
    have a1 : 0 ≤ t - x 1 := by linarith
    have a2 : t - x 2 ≤ 0 := by linarith
    have a3 : t - x 3 ≤ 0 := by linarith
    have b01 : x 0 - x 1 < 0 := by linarith
    have b02 : x 0 - x 2 < 0 := by linarith
    have b03 : x 0 - x 3 < 0 := by linarith
    have b12 : x 1 - x 2 < 0 := by linarith
    have b13 : x 1 - x 3 < 0 := by linarith
    have b23 : x 2 - x 3 < 0 := by linarith
    have neg {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) : a * b * c < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc
    rw [one_sub_sum_cubicWeight hx.injective]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos a0 a2) a3)
        (div_nonneg_of_nonpos (by norm_num) (neg b01 b12 b13).le)
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0 a1) a3)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (neg b02 b12 b23).le)
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0 a1) a2)
        (div_nonneg_of_nonpos (by norm_num) (neg b03 b13 b23).le)
    · exact div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos a1 a2) a3) (neg b01 b02 b03).le
  rcases hx with hx | hx
  · rw [Set.uIcc_of_le (hx (by decide : (1 : Fin 4) < 2)).le] at ht
    exact mono hx ht.1 ht.2
  · rw [Set.uIcc_of_ge (hx (by decide : (1 : Fin 4) < 2)).le] at ht
    rw [← cubicWeight_neg]
    exact mono (x := fun i => -x i) (fun i j h => neg_lt_neg (hx h)) (neg_le_neg ht.2) (neg_le_neg ht.1)

end Bjerknes.Advection

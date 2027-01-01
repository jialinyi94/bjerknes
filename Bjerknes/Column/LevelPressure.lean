module

public import Bjerknes.Column.LayerCoefficients
public import Bjerknes.Column.LayerOperator
public import Bjerknes.Column.TwoLevels

/-!
# Does pressure at a level lie inside its layer?

With finite differences the pressure of a layer lies between the pressures at its two sides. With
finite elements it is an integral over the whole column, whose weights can be negative, so this is
not automatic. Thickness means `DELP` after the rescaling in setup.

For any number of layers, and any operator that is exact for constants:

* `levelPressure_eq`: pressure at a level is the sum of the layers above, half of its own layer, and
  `levelDefect`, which depends only on how `dp / dη` in other layers differs from its own.
* `levelPressure_mem_iff`: if pressure at the two sides is the sum of the thicknesses above, the level
  lies inside its layer exactly when the absolute value of the defect is smaller than half the layer.
* `levelPressure_mem`: a sufficient condition on the thicknesses that allows for the half-level
  pressures of the program, which are not rescaled and so differ from those sums.
  `vertical/results.md` records that the code's own levels meet it.
* `levelPressure_mem_of_mem_Icc`: a level inside its layer at two surface pressures is so between them.
* `layerMatrix_levelPressure_mem_iff`: the criterion for OpenIFS with its default levels in `η`.
  `sum_layerMatrix_etaFull` gives the hypothesis of the other theorems.

For two layers, where the matrix is known in numbers:

* `twoLevel_pressure_lt`: for positive thicknesses the lower level has the higher pressure.
* `twoLevel_pressure_pos_iff`: pressure at the upper level is positive exactly when the ratio of the
  lower to the upper thickness is below 81129 / 10289, about 7.885.
* `twoLevel_pressure_lt_surface_iff`: pressure at the lower level is below surface pressure exactly
  when the ratio of the upper to the lower thickness is below 81499 / 10659, about 7.646.
* `twoLevel_pressure_negative`, `twoLevel_pressure_above_surface`: both can fail with positive
  thicknesses and level coefficients that `SUVV1` and `SUVERT` accept.

So a condition on the thicknesses is needed. This does not say that it fails on levels in use.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

section AnyNumberOfLayers

variable {n k : ℕ} {M : ℕ → ℕ → ℝ} {r dp ph dA dB : ℕ → ℝ}

/-- Row `k` of the operator minus plain summation over the layers above. `(r j)⁻¹` is the thickness of
layer `j` in `η`. -/
noncomputable def rowDefect (M : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (k j : ℕ) : ℝ :=
  M k j - if j < k then (r j)⁻¹ else 0

/-- What the other layers add to the pressure at level `k`. `dp j * r j` is `dp / dη` in layer `j`. -/
noncomputable def levelDefect (n : ℕ) (M : ℕ → ℕ → ℝ) (r dp : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range n, rowDefect M r k j * (dp j * r j - dp k * r k)

/-- **Pressure at a level**, for an operator that is exact for constants at this level. -/
theorem levelPressure_eq (hk : k < n) (hr : ∀ j < n, r j ≠ 0)
    (hM : ∑ j ∈ range n, M k j = ∑ j ∈ range k, (r j)⁻¹ + (r k)⁻¹ / 2) :
    integralOfDiff n M r dp k = ∑ j ∈ range k, dp j + dp k / 2 + levelDefect n M r dp k := by
  have cut (f : ℕ → ℝ) : ∑ j ∈ range n, (if j < k then f j else 0) = ∑ j ∈ range k, f j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h1 : levelDefect n M r dp k = integralOfDiff n M r dp k
      - ∑ j ∈ range n, (if j < k then (r j)⁻¹ * (dp j * r j) else 0)
      - (∑ j ∈ range n, M k j - ∑ j ∈ range n, if j < k then (r j)⁻¹ else 0) * (dp k * r k) := by
    rw [levelDefect, integralOfDiff, integralAbove, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold rowDefect
    split_ifs <;> ring
  have h2 : ∑ j ∈ range k, (r j)⁻¹ * (dp j * r j) = ∑ j ∈ range k, dp j :=
    sum_congr rfl fun j hj => by
      have := hr j ((mem_range.1 hj).trans hk)
      field_simp
  rw [cut, cut, h2, hM, add_sub_cancel_left] at h1
  have := hr k hk
  have h3 : (r k)⁻¹ / 2 * (dp k * r k) = dp k / 2 := by field_simp
  rw [h3] at h1
  linarith

/-- **When pressure at a level lies inside its layer**, if pressure at the two sides is the sum of the
thicknesses above. -/
theorem levelPressure_mem_iff (hk : k < n) (hr : ∀ j < n, r j ≠ 0)
    (hM : ∑ j ∈ range n, M k j = ∑ j ∈ range k, (r j)⁻¹ + (r k)⁻¹ / 2) :
    integralOfDiff n M r dp k ∈ Set.Ioo (∑ j ∈ range k, dp j) (∑ j ∈ range (k + 1), dp j)
      ↔ |levelDefect n M r dp k| < dp k / 2 := by
  rw [levelPressure_eq hk hr hM, sum_range_succ, Set.mem_Ioo, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **A sufficient condition on the thicknesses**, for any half-level pressures `ph`. The half levels of
the program are not rescaled, so `ph` differs from the sum of the thicknesses above; `e` bounds
that difference at the two sides of the layer. -/
theorem levelPressure_mem {e : ℝ} (hk : k < n) (hr : ∀ j < n, r j ≠ 0)
    (hM : ∑ j ∈ range n, M k j = ∑ j ∈ range k, (r j)⁻¹ + (r k)⁻¹ / 2)
    (h0 : |ph k - ∑ j ∈ range k, dp j| ≤ e) (h1 : |ph (k + 1) - ∑ j ∈ range (k + 1), dp j| ≤ e)
    (h : ∑ j ∈ range n, |rowDefect M r k j| * |dp j * r j - dp k * r k| + e < dp k / 2) :
    integralOfDiff n M r dp k ∈ Set.Ioo (ph k) (ph (k + 1)) := by
  have hd : |levelDefect n M r dp k|
      ≤ ∑ j ∈ range n, |rowDefect M r k j| * |dp j * r j - dp k * r k| :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => abs_mul _ _)
  rw [sum_range_succ] at h1
  rw [levelPressure_eq hk hr hM]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨a1, a2⟩ := abs_le.1 h0
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  constructor <;> linarith

/-- **Two surface pressures are enough.** `A` and `B` are the half-level coefficients. If pressure at a
level lies inside its layer for the surface pressures `p₁` and `p₂`, it does so for all between them. -/
theorem levelPressure_mem_of_mem_Icc {A B : ℕ → ℝ} {p₁ p₂ ps : ℝ} (hps : ps ∈ Set.Icc p₁ p₂)
    (h₁ : integralOfDiff n M r (thickness dA dB p₁) k
      ∈ Set.Ioo (A k + B k * p₁) (A (k + 1) + B (k + 1) * p₁))
    (h₂ : integralOfDiff n M r (thickness dA dB p₂) k
      ∈ Set.Ioo (A k + B k * p₂) (A (k + 1) + B (k + 1) * p₂)) :
    integralOfDiff n M r (thickness dA dB ps) k
      ∈ Set.Ioo (A k + B k * ps) (A (k + 1) + B (k + 1) * ps) := by
  rw [integral_thickness, Set.mem_Ioo] at *
  rcases hps.1.eq_or_lt with rfl | hlt
  · exact h₁
  obtain ⟨l1, u1⟩ := h₁
  obtain ⟨l2, u2⟩ := h₂
  have s1 : 0 ≤ p₂ - ps := sub_nonneg.2 hps.2
  have s2 : 0 < ps - p₁ := sub_pos.2 hlt
  have s : 0 < p₂ - p₁ := by linarith
  constructor <;> refine lt_of_mul_lt_mul_left ?_ s.le
  · nlinarith [mul_le_mul_of_nonneg_left l1.le s1, mul_lt_mul_of_pos_left l2 s2]
  · nlinarith [mul_le_mul_of_nonneg_left u1.le s1, mul_lt_mul_of_pos_left u2 s2]

/-- One over the default thickness of layer `j` in `η` (`VFE_RDETAH`), for `N` layers. -/
noncomputable def etaRate (N j : ℕ) : ℝ := 1 / (etaHalf N (j + 1) - etaHalf N j)

/-- **The criterion for OpenIFS**, with its own matrix and its default levels, for `n + 2` layers. -/
theorem layerMatrix_levelPressure_mem_iff (hk : k < n + 2) :
    integralOfDiff (n + 2) (layerMatrix n (etaFull (n + 2))) (etaRate (n + 2)) dp k
        ∈ Set.Ioo (∑ j ∈ range k, dp j) (∑ j ∈ range (k + 1), dp j)
      ↔ |levelDefect (n + 2) (layerMatrix n (etaFull (n + 2))) (etaRate (n + 2)) dp k| < dp k / 2 := by
  refine levelPressure_mem_iff hk (fun j hj => ?_) ?_
  · exact one_div_ne_zero (sub_pos.2 (etaHalf_lt (by omega) (by omega))).ne'
  · simp only [sum_layerMatrix_etaFull hk, etaRate, one_div, inv_inv]

end AnyNumberOfLayers

/-- Pressure at level `k` of two layers with thicknesses `dp` (`PRESF`); `k = 2` is the surface. -/
noncomputable def twoLevelPressure (dp : ℕ → ℝ) (k : ℕ) : ℝ :=
  integralOfDiff 2 twoLevelMatrix (fun _ => 2) dp k

variable {dp : ℕ → ℝ}

private theorem twoLevelPressure_zero :
    twoLevelPressure dp 0 = (81129 * dp 0 - 10289 * dp 1) / 141680 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

private theorem twoLevelPressure_one :
    twoLevelPressure dp 1 = (21717 * dp 0 + 8643 * dp 1) / 20240 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

private theorem twoLevelPressure_two :
    twoLevelPressure dp 2 = (1767 * dp 0 + 1775 * dp 1) / 1771 := by
  simp only [twoLevelPressure, integralOfDiff, integralAbove, sum_range_succ, range_zero, sum_empty,
    twoLevelMatrix]
  ring

/-- Pressure increases from the upper to the lower level. -/
theorem twoLevel_pressure_lt (h0 : 0 < dp 0) (h1 : 0 < dp 1) :
    twoLevelPressure dp 0 < twoLevelPressure dp 1 := by
  rw [twoLevelPressure_zero, twoLevelPressure_one]
  linarith

/-- **When pressure at the upper level is positive.** -/
theorem twoLevel_pressure_pos_iff :
    0 < twoLevelPressure dp 0 ↔ 10289 * dp 1 < 81129 * dp 0 := by
  rw [twoLevelPressure_zero]
  constructor <;> intro h <;> linarith

/-- **When pressure at the lower level is below surface pressure.** -/
theorem twoLevel_pressure_lt_surface_iff :
    twoLevelPressure dp 1 < twoLevelPressure dp 2 ↔ 10659 * dp 0 < 81499 * dp 1 := by
  rw [twoLevelPressure_one, twoLevelPressure_two]
  constructor <;> intro h <;> linarith

/-- **Pressure at a level can be negative.** The half levels have `A = 0, 1000, 0` Pa and
`B = 0, 0, 1`, so the upper layer is 10 hPa thick. After the rescaling both thicknesses are positive
and integrate to the surface pressure, 1013.25 hPa; pressure at the upper level is negative. `SUSTA`,
which runs after `SUVERT`, takes the logarithm of this pressure. -/
theorem twoLevel_pressure_negative :
    let r : ℕ → ℝ := fun _ => 2
    let b := adjustedB 2 twoLevelMatrix r fun i => if i = 0 then 0 else 1
    let a := adjustedA 2 twoLevelMatrix r 101325 (fun i => if i = 0 then 1000 else -1000) b
    let dp := thickness a b 101325
    0 < dp 0 ∧ 0 < dp 1 ∧ twoLevelPressure dp 2 = 101325 ∧ twoLevelPressure dp 0 < 0 := by
  intro r b a dp
  rw [twoLevelPressure_zero, twoLevelPressure_two]
  norm_num [dp, a, b, r, thickness, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
    integralAbove, sum_range_succ, twoLevelMatrix]

/-- **Pressure at a level can exceed surface pressure**, with all pressures positive. The half levels
have `A = 0` and `B = 0, 9/10, 1`. -/
theorem twoLevel_pressure_above_surface :
    let r : ℕ → ℝ := fun _ => 2
    let b := adjustedB 2 twoLevelMatrix r fun i => if i = 0 then 9 / 10 else 1 / 10
    let a := adjustedA 2 twoLevelMatrix r 101325 (fun _ => 0) b
    let dp := thickness a b 101325
    0 < dp 0 ∧ 0 < dp 1 ∧ 0 < twoLevelPressure dp 0 ∧ twoLevelPressure dp 2 = 101325 ∧
      101325 < twoLevelPressure dp 1 := by
  intro r b a dp
  rw [twoLevelPressure_zero, twoLevelPressure_one, twoLevelPressure_two]
  norm_num [dp, a, b, r, thickness, adjustedA, adjustmentFactor, adjustedB, integralOfDiff,
    integralAbove, sum_range_succ, twoLevelMatrix]

end Bjerknes.Column

module

import Bjerknes.Column.LayerOperator
import Bjerknes.Column.OperatorExactness
import Bjerknes.Column.TwoLevels

/-!
# Example: the two-layer operator of OpenIFS is exact only on constants

The space `W` is the one that `Bjerknes.Column.TwoLevels` projects onto: cubic splines with a knot at
1/2 that vanish at the top.
-/

open Bjerknes.Column Set Filter Topology Polynomial

namespace BjerknesTest.OperatorExactness

theorem spline_isCubicSpline (b : Fin 4 → ℝ) : IsCubicSpline {1 / 2} (spline b) where
  contDiff := by
    unfold spline
    exact (by fun_prop : ContDiff ℝ 2 fun s : ℝ => b 0 * s + b 1 * s ^ 2 + b 2 * s ^ 3).add
      (contDiff_const.mul (contDiff_truncatedCube _))
  eventuallyEq x hx := by
    have hx : x ≠ 1 / 2 := by simpa using hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨C (b 0) * X + C (b 1) * X ^ 2 + C (b 2) * X ^ 3, by compute_degree, ?_⟩
      filter_upwards [Iio_mem_nhds h] with y hy
      have : max (y - 1 / 2) 0 = 0 := max_eq_right (by linarith [mem_Iio.1 hy])
      simp only [spline, this]
      simp
    · refine ⟨C (b 0) * X + C (b 1) * X ^ 2 + C (b 2) * X ^ 3 + C (b 3) * (X - C (1 / 2)) ^ 3,
        by compute_degree, ?_⟩
      filter_upwards [Ioi_mem_nhds h] with y hy
      have : max (y - 1 / 2) 0 = y - 1 / 2 := max_eq_left (by linarith [mem_Ioi.1 hy])
      simp only [spline, this]
      simp

/-- The space that the two-layer operator projects onto. -/
noncomputable def W : Submodule ℝ (ℝ → ℝ) where
  carrier := range spline
  add_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b + c, by funext s; simp only [spline, Pi.add_apply]; ring⟩
  zero_mem' := ⟨0, by funext s; simp [spline]⟩
  smul_mem' := by
    rintro a _ ⟨b, rfl⟩
    exact ⟨a • b, by funext s; simp only [spline, Pi.smul_apply, smul_eq_mul]; ring⟩

/-- All hypotheses of `projectedIntegral_exact_iff` are met by the two-layer construction. -/
theorem twoLevel_exact_iff {c b : Fin 4 → ℝ} (h0 : deriv (cubic c) 0 = 0)
    (h1 : deriv (cubic c) 1 = 0) (hb : IsProjectedIntegral c b) :
    (∀ s ∈ Icc (0 : ℝ) 1, spline b s = ∫ t in (0 : ℝ)..s, cubic c t)
      ↔ ∀ s ∈ Icc (0 : ℝ) 1, cubic c s = cubic c 0 := by
  refine projectedIntegral_exact_iff (K := {1 / 2}) (W := W) ?_
    ⟨![1, 0, 0, 0], by funext s; simp [spline]⟩ (by unfold cubic; fun_prop) h0 h1
    ⟨⟨b, rfl⟩, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact spline_isCubicSpline b
  · rintro _ ⟨v, rfl⟩
    exact hb v

end BjerknesTest.OperatorExactness

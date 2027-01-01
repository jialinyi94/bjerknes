module

import Bjerknes.Column.BSpline

/-!
# Examples: B-splines and knots
-/

open Bjerknes.Column

namespace BjerknesTest.BSpline

/-- One interior knot in the middle, as the output splines have with two layers. -/
theorem isKnots : IsKnots 1 fun _ => 1 / 2 where
  pos _ _ := by norm_num
  lt_one _ _ := by norm_num
  lt i j hij hj := by omega

/-- The five cubic B-splines at 1/4. They add up to 1. -/
example : (List.range 5).map (fun i => bspline 1 (fun _ => 1 / 2) 3 i (1 / 4))
    = [1 / 8, 19 / 32, 1 / 4, 1 / 32, 0] := by
  norm_num [List.range_succ, bspline, knots]

/-- At the surface only the last one is not zero. -/
example : (List.range 5).map (fun i => bspline 1 (fun _ => 1 / 2) 3 i 1) = [0, 0, 0, 0, 1] := by
  norm_num [List.range_succ, bspline, knots]

/-- They are independent: all hypotheses can be met. -/
example {y : ℕ → ℝ} (hy : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    ∑ i ∈ Finset.range 5, y i * bspline 1 (fun _ => 1 / 2) 3 i s = 0) : y 2 = 0 :=
  bspline_independent isKnots hy 2 (by norm_num)

/-- With the default levels the program builds `layerOperator`, for any number of layers. -/
example (n : ℕ) : programOperator n (etaFull (n + 2)) = layerOperator n (etaFull (n + 2)) :=
  (programOperator_eq (isLevels_etaFull n)).1

end BjerknesTest.BSpline

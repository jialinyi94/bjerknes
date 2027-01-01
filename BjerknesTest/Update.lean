module

import Bjerknes.Advection.Update

/-!
# Examples for the new values after advection
-/

open Bjerknes.Advection Bjerknes.Column

namespace BjerknesTest.Update

/-- Ten levels with equal distances. -/
def eta (k : ℕ) : ℚ := k / 10

/-- A departure point at longitude 13/10, latitude 1/2 and vertical coordinate 9/20, on a grid with distance one. -/
def point : Stencil ℚ :=
  stencilAt 10 eta (fun _ => 0) 0 ![2, 1, 0, -1] (fun _ => 1) (fun _ => 1) (1 / 2) (13 / 10) (9 / 20) 4

/-- **Six levels are used here, and fields that are linear in every direction are reproduced**, for temperature and for
the terms that are interpolated linearly. -/
example :
    let f : Around ℚ := fun k j i => 200 + 3 * eta k + 5 * ![2, 1, 0, -1] j + 7 * (i.val : ℚ)
    point.six = true ∧ point.level = 3 ∧ point.temperature (1 / 10 ^ 13) f = 200 + 3 * (9 / 20) + 5 / 2 + 7 * (13 / 10)
      ∧ point.slow f = 200 + 3 * (9 / 20) + 5 / 2 + 7 * (13 / 10) := by
  decide +kernel

/-- Near the top four levels are used. -/
example : (stencilAt 10 eta (fun _ => 0) 0 ![2, 1, 0, -1] (fun _ => 1) (fun _ => 1) (1 / 2) (13 / 10) (1 / 4) 2).six
    = false := by
  decide +kernel

/-- The same stencil for real numbers. -/
noncomputable def realPoint : Stencil ℝ :=
  stencilAt 10 (fun k => (k : ℝ) / 10) (fun _ => 0) 0 ![2, 1, 0, -1] (fun _ => 1) (fun _ => 1) (1 / 2) (13 / 10) (9 / 20) 4

/-- **Surface pressure at the foot of a mountain**, in one layer. The term for the height of the ground is 1/10 at one
point and zero elsewhere, and the logarithm of surface pressure is smaller by the same amount. It does not change. -/
example :
    let g : ℕ → Fin 4 → Fin 4 → ℝ := fun _ j i => if j = 1 ∧ i = 1 then 1 / 10 else 0
    newPressure 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => realPoint) (fun l j i => 23 / 2 - g l j i) g
      (fun _ _ _ _ => 0) (fun _ => 0) (1 / 10) = 23 / 2 - 1 / 10 :=
  newPressure_ground (by simp [integralOfDiff, integralAbove]) _ (fun _ _ _ => sub_add_cancel _ _) _

/-- Water that is not negative at any point stays so. -/
example {f : Around ℝ} (h : ∀ k j i, f k j i ∈ Set.Icc 0 1) : realPoint.vapour (1 / 10 ^ 13) f ∈ Set.Icc 0 1 :=
  vapour_mem _ _ (fun _ => by norm_num [realPoint, stencilAt]) fun _ _ _ _ _ _ => h _ _ _

end BjerknesTest.Update

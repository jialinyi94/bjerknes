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

/-- **All terms of the wind.** The fields and the terms at the departure point are uniform, so the wind there is 1 + 3
and 2 + 4. It is turned, and the terms 10 and 20 at the arrival point are added. -/
example : newWind point (3 / 5) (4 / 5) (fun _ _ _ => 1) (fun _ _ _ => 2) (fun _ _ _ => 3) (fun _ _ _ => 4) 10 20
    = (10 + 3 / 5 * 4 + 4 / 5 * 6, 20 - 4 / 5 * 4 + 3 / 5 * 6) := by
  decide +kernel

/-- **All terms of temperature.** At level `k` the temperature is `200 + k`, the correction `k` and the term for the
ground 2. The point lies at level 9/2, so the sum there is 200 + 3 * 9/2. The terms 1 and 2 are added, and the
correction 5 times 3 at the arrival level 5 is subtracted. -/
example : newTemperature point (1 / 10 ^ 13) (fun k => (k : ℚ)) (fun k _ _ => 200 + k) (fun _ _ _ => 1) (fun _ _ => 2)
      5 3 2
    = 200 + 3 * (9 / 2) + 1 + 2 - 5 * 3 := by
  decide +kernel

/-- **All terms of surface pressure**, in two layers with shares 1/4 and 3/4. -/
example : newPressure 2 (fun _ _ => 1) (fun _ => 1) (fun i => if i = 0 then 1 / 4 else 3 / 4) (fun _ => point)
    (fun i _ _ => 10 + i) (fun _ _ _ => 5) (fun i _ _ _ => 1 + i) (fun i => 20 + i) 7
    = 1 / 4 * (10 + 5 + 1 + 20) + 3 / 4 * (11 + 5 + 2 + 21) - (7 : ℚ) := by
  decide +kernel

/-- The same stencil for real numbers. -/
noncomputable def realPoint : Stencil ℝ :=
  stencilAt 10 (fun k => (k : ℝ) / 10) (fun _ => 0) 0 ![2, 1, 0, -1] (fun _ => 1) (fun _ => 1) (1 / 2) (13 / 10) (9 / 20)
    4

/-- **Surface pressure at the foot of a mountain**, in one layer. The term for the height of the ground is 1/10 at one
point and zero elsewhere, and the logarithm of surface pressure is smaller by the same amount. It does not change. -/
example :
    let g : ℕ → Fin 4 → Fin 4 → ℝ := fun _ j i => if j = 1 ∧ i = 1 then 1 / 10 else 0
    newPressure 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => realPoint) (fun l j i => 23 / 2 - g l j i) g
      (fun _ _ _ _ => 0) (fun _ => 0) (1 / 10) = 23 / 2 - 1 / 10 :=
  newPressure_ground (by simp [integralOfDiff, integralAbove]) _ (fun _ _ _ => sub_add_cancel _ _) (sub_add_cancel _ _)

/-- Water that is not negative at any point stays so. -/
example {f : Around ℝ} (h : ∀ k j i, f k j i ∈ Set.Icc 0 1) : realPoint.vapour (1 / 10 ^ 13) f ∈ Set.Icc 0 1 :=
  vapour_mem _ _ (fun _ => by norm_num [realPoint, stencilAt]) fun _ _ _ _ _ _ => h _ _ _

/-- The same for cloud water. -/
example {f : Around ℝ} (h : ∀ k j i, f k j i ∈ Set.Icc 0 1) : realPoint.condensate f ∈ Set.Icc 0 1 :=
  condensate_mem _ fun _ _ _ _ _ _ => h _ _ _

/-- **Wind that moves from a pole to the equator keeps its speed.** -/
example (U V : Around ℝ) :
    let x := newWind realPoint (turnCos 1 0 1 (Real.pi / 2)) (turnSin 1 0 1 (Real.pi / 2)) U V (fun _ _ _ => 0)
      (fun _ _ _ => 0) 0 0
    x.1 ^ 2 + x.2 ^ 2 = realPoint.wind U ^ 2 + realPoint.wind V ^ 2 :=
  newWind_speed _ (by simp [position, PiLp.inner_apply, Fin.sum_univ_three]) _ _

end BjerknesTest.Update

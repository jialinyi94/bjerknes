module

import Bjerknes.Physics.BoundaryLayerHeight
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Examples for the height of the boundary layer

Four layers 100 m apart, with made-up numbers and a gravity of 10.
-/

open Bjerknes.Physics

namespace BjerknesTest.BoundaryLayerHeight

def R : ℕ → ℚ := fun k => if k = 1 then -1 else if k = 2 then 1 / 8 else if k = 3 then 5 / 8 else 0

def φ : ℕ → ℚ := fun k => 1000 * k

/-- The third layer above the lowest one is the first above 1/4. -/
theorem found : search (1 / 4) R 3 0 = some (2 + 1) := by norm_num [search, R]

/-- The number is 1/8 at 200 m and 5/8 at 300 m, so it is 1/4 at 225 m. -/
example : height 10 (1 / 4) 1000 R φ 3 = 225 := by
  rw [height_of_search found]
  norm_num [crossing, R, φ]

example : R 2 + (10 * height 10 (1 / 4) 1000 R φ 3 - φ 2) / (φ 3 - φ 2) * (R 3 - R 2) = 1 / 4 :=
  height_eq (by norm_num) (by norm_num [R]) (by norm_num) (by norm_num [φ]) found

example : φ 2 / 10 ≤ height 10 (1 / 4) 1000 R φ 3 ∧ height 10 (1 / 4) 1000 R φ 3 ≤ φ 3 / 10 :=
  ⟨le_height (by norm_num) (by norm_num [R]) (by norm_num) (by norm_num [φ]) found,
    height_le (by norm_num) (by norm_num [R]) (by norm_num) (by norm_num [φ]) found⟩

example : R 1 ≤ 1 / 4 := (search_spec found).2.2.2 1 (by norm_num) (by norm_num)

/-- With only two layers above the lowest one the search finds nothing. -/
theorem nothing : search (1 / 4) R 2 0 = none := by norm_num [search, R]

example : height 10 (1 / 4) 1000 R φ 2 = 1000 := by rw [height, nothing]

example : R 2 ≤ 1 / 4 := search_none nothing (by norm_num) (by norm_num)

/-- Air that is 1 % lighter for its height 100 m up, with a wind of 10 m/s: the number is 1/10. -/
example : richardson (1990 : ℚ) 0 2000 1000 100 = 1 / 10 := by norm_num [richardson]

/-- The same air in a column, with `cp = 1` and without vapour. -/
example : bulkNumber (1 : ℚ) 0 0 (1 / 100) (fun k => if k = 0 then 1990 else 1000) 0 (fun k => 1000 * k) (fun _ => 6)
    (fun _ => 8) 1 = 1 / 10 := by norm_num [bulkNumber, richardson, moistStatic]

end BjerknesTest.BoundaryLayerHeight

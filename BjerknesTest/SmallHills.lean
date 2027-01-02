module

import Bjerknes.Physics.SmallHills
import Mathlib.Tactic.NormNum

/-!
# Examples for the drag of small hills

With the default factor 24, a standard deviation of 50 m and a wind of 10 m/s.
-/

open Bjerknes.Physics

namespace BjerknesTest.SmallHills

example : 0 ≤ hillDrag 24 50 0.01 6 8 100 := hillDrag_nonneg (by norm_num) (by norm_num)

/-- The drag is not zero. -/
example : 0 < hillDrag 24 50 0.01 6 8 100 := by
  rw [hillDrag, ite_eq_left (by norm_num), hillFactor]
  positivity

example : hillDrag 24 50 0.01 6 8 200 ≤ hillDrag 24 50 0.01 6 8 100 :=
  hillDrag_le (by norm_num) (by norm_num) (by norm_num)

/-- Also across 5000 m, where the program sets it to zero. -/
example : hillDrag 24 50 0.01 6 8 6000 = 0 ∧ hillDrag 24 50 0.01 6 8 6000 ≤ hillDrag 24 50 0.01 6 8 4000 :=
  ⟨by rw [hillDrag, ite_eq_right (by norm_num)], hillDrag_le (by norm_num) (by norm_num) (by norm_num)⟩

example : hillDrag 24 (2 * 50) 0.01 6 8 100 = 4 * hillDrag 24 50 0.01 6 8 100 := by
  rw [hillDrag_sq]
  norm_num

end BjerknesTest.SmallHills

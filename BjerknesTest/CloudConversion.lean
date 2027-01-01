module

import Bjerknes.Physics.CloudConversion
import Mathlib.Tactic.NormNum

/-!
# Examples for cloud water that becomes rain or snow

With `p` = 2 in place of 1.47 and made-up amounts, so that the numbers are exact.
-/

open Bjerknes.Physics

namespace BjerknesTest.CloudConversion

/-- A step in which a third of what is there at the start would merge, at the rate of the start, per amount left. -/
example : left (1 / 3 * 1 * 1 ^ (2 : ℝ)) 1 = 3 / 4 := by norm_num [left]

example : left (1 / 3 * 1 * 1 ^ (2 : ℝ)) 1 ≤ exactLeft 2 (1 / 3) 1 1 :=
  left_le_exactLeft (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : exactLeft 2 (1 / 3) 1 0 = 1 := exactLeft_zero (by norm_num) (by norm_num)
example := exactLeft_hasDerivAt (p := 2) (c := 1 / 3) (q := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)
example : exactLeft 2 (1 / 3) 1 1 ≤ exactLeft 2 (1 / 3) 2 1 :=
  exactLeft_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **More at the start leaves less at the end**: 1/2 of 1, but 2/5 of 2. -/
example : left (1 * 2 ^ (2 : ℝ)) 2 < left (1 * 1 ^ (2 : ℝ)) 1 :=
  left_strictAntiOn (p := 2) (c := 1) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 one_le_two) one_lt_two

example : left (1 * 2 ^ (2 : ℝ)) 2 = 2 / 5 := by norm_num [left]
example : left (1 * 1 ^ (2 : ℝ)) 1 = 1 / 2 := by norm_num [left]

/-- Snow collects with the largest number that the program allows. -/
example : (4 : ℝ) / (1 + 1) ≤ left (3 / 4) 4 := le_left (by norm_num) (by norm_num) (by norm_num)

/-- Ice at the critical amount, in a step of 3600 s at 0 °C: at least 1 of 4.6 parts is left. -/
example : (1 : ℝ) / (1 + 3.6) ≤ left (aggregation 3.6 1 1) 1 :=
  le_left (by norm_num) (aggregation_mem (by norm_num)).1 (aggregation_mem (by norm_num)).2

end BjerknesTest.CloudConversion

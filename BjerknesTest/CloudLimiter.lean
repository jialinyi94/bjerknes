module

import Bjerknes.Physics.CloudLimiter
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Examples for the limiter of the cloud scheme
-/

open Bjerknes.Physics Water Finset

namespace BjerknesTest.CloudLimiter

/-- The gains from a list of transfers: from, to and amount. -/
def gains (l : List (Water × Water × ℚ)) (a b : Water) : ℚ :=
  (l.map fun t => if (t.1, t.2.1) = (b, a) then t.2.2 else if (t.1, t.2.1) = (a, b) then -t.2.2 else 0).sum

/-- One unit of every kind, and 5 of vapour. -/
def amount : Water → ℚ
  | vapour => 5
  | _ => 1

/-- A chain that the program never computes: liquid feeds ice, ice feeds rain, and rain evaporates. -/
def chain : Water → Water → ℚ := gains [(liquid, ice, 10), (ice, rain, 10), (rain, vapour, 12)]

/-- The program deals with liquid first, then with rain, then with ice. -/
def order : List Water := [liquid, rain, ice, snow, vapour]

example : order.Pairwise fun i j =>
    affordable (1 / 10 ^ 14) amount chain i ≤ affordable (1 / 10 ^ 14) amount chain j := by
  decide +kernel

/-- **The limiter can fail.** It allows rain to lose 6 because it expects 10 from ice. But ice gets only 1 from liquid,
so it can give only 10/9. Rain, of which there was 1, ends at -35/9. Vapour can afford its losses here: it has none. -/
example : ∀ j, amount j + ∑ k, limitInOrder (1 / 10 ^ 14) amount chain order j k
    = match j with | liquid => 0 | ice => 8 / 9 | rain => -35 / 9 | snow => 1 | vapour => 11 := by
  decide +kernel

/-- Below 0 °C: rain freezes and evaporates, more than there is, and snow sublimates. -/
def cold : Water → Water → ℚ := gains [(rain, snow, 1), (rain, vapour, 2), (snow, vapour, 1 / 2), (vapour, liquid, 1)]

/-- The hypotheses of `cloudLimiter_ge` can be met. -/
example : ∀ j, -(1 / 10 ^ 14 : ℚ) ≤ amount j
    + ∑ k, limitInOrder (1 / 10 ^ 14) amount cold [rain, liquid, ice, snow, vapour] j k :=
  cloudLimiter_ge (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.inl rfl) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

end BjerknesTest.CloudLimiter

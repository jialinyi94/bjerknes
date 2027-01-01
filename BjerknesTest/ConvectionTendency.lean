module

import Bjerknes.Physics.ConvectionTendency
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the energy of a column that convection changes

Two layers of mass 1, a step of 1 and made-up numbers, with `cp = 1`, `Lv = 2` and `Ls = 3`.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.ConvectionTendency

/-- A draught brings vapour and heat from the lower layer to the upper one. Cloud water 1/4 and precipitation 1/4 form
there, and `ice` of the cloud water is ice. -/
def column (ice : ℚ) : Draughts ℚ where
  mass _ := 1
  T k := if k = 0 then 5 else 10
  Th _ := 7
  q k := if k = 0 then 1 / 2 else 3
  qh _ := 1
  geo _ := 1
  flux k := if k = 1 then 1 else 0
  dry k := if k = 1 then 12 else 0
  moist k := if k = 1 then 2 else 0
  water k := if k = 1 then 1 / 8 else 0
  formed k := if k = 0 then 1 / 4 else 0
  given k := if k = 0 then 1 / 4 else 0
  givenLiquid k := if k = 0 then 1 / 4 - ice else 0
  givenIce k := if k = 0 then ice else 0
  rain _ := 0
  snow _ := 0
  freezing _ := 0
  melting _ := 0
  latent _ := 2

/-- **Without ice the column keeps `cp * T + Lv * q`**, though both change. -/
example : ∑ k ∈ range 2, (column 0).mass k * (1 * (((column 0).heat 1 2 3 1).new 1 k - (column 0).T k)
    + 2 * ((column 0).vapour.new 1 k - (column 0).q k)) = 0 := by
  refine Draughts.column_enthalpy_liquid one_ne_zero (by norm_num) (fun k _ => by norm_num [column]) (fun k hk => ?_)
    (by norm_num [column]) (by norm_num [column]) (fun k hk => ?_) (fun k _ => by norm_num [column]) (fun k hk => ?_)
  all_goals interval_cases k <;> norm_num [ConvectionColumn.diag, Draughts.vapour, column]
example : (column 0).vapour.new 1 0 ≠ 1 / 2 ∧ ((column 0).heat 1 2 3 1).new 1 0 ≠ 5 := by
  norm_num [ConvectionColumn.new, ConvectionColumn.rhs, ConvectionColumn.diag, Draughts.vapour, Draughts.heat,
    Draughts.heating, column]

/-- **If 1/8 of the cloud water is ice, the column gains the heat of freezing it.** -/
example : ∑ k ∈ range 2, (column (1 / 8)).mass k * (1 * (((column (1 / 8)).heat 1 2 3 1).new 1 k - (column (1 / 8)).T k)
    + 2 * ((column (1 / 8)).vapour.new 1 k - (column (1 / 8)).q k)) = 1 / 8 := by
  rw [Draughts.column_enthalpy one_ne_zero (by norm_num) (fun k _ => by norm_num [column]) (fun k hk => ?_)
    (by norm_num [column]) (by norm_num [column]) (fun k hk => ?_)]
  · norm_num [sum_range_succ, column]
  all_goals interval_cases k <;> norm_num [ConvectionColumn.diag, Draughts.vapour, column]

end BjerknesTest.ConvectionTendency

module

import Bjerknes.Physics.ConvectionOutput
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for what the convection scheme returns

Two layers of mass 1, a step of 1 and made-up numbers, with `cp = 1`, `Lv = 2` and `Ls = 3`.
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.ConvectionOutput

/-- A draught brings vapour and heat from the lower layer to the upper one. The upper layer hands over 1/4 of cloud
water and 1/8 of rain, and 1/4 becomes rain that falls. -/
def column : Draughts ℚ where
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
  givenLiquid k := if k = 0 then 1 / 4 else 0
  givenIce _ := 0
  rain k := if k = 0 then 1 / 8 else 0
  snow _ := 0
  freezing _ := 0
  melting _ := 0
  latent _ := 2

/-- The flux of rain. -/
def rain : ℕ → ℚ := fun k => if k = 0 then 0 else 1 / 4

theorem diag_ne (k : ℕ) (hk : k < 2) : column.vapour.diag 1 k ≠ 0 := by
  interval_cases k <;> norm_num [ConvectionColumn.diag, Draughts.vapour, column]

/-- **The program finds a flux of vapour of 1/8 through the ground**, which is the rain for the cloud scheme. -/
theorem ground : vapourFlux column.mass (fun k => (column.vapour.new 1 k - column.q k) / 1) (fun k => rain k + 0)
    (fun k => column.givenLiquid k + column.givenIce k) 2 = 1 / 8 := by
  rw [vapourFlux_ground (Ps := fun _ => 0) one_ne_zero (fun _ _ => one_ne_zero) diag_ne (by norm_num [column])
    (by norm_num [column]) (by norm_num [rain]) fun k hk => by interval_cases k <;> norm_num [column, rain]]
  norm_num [sum_range_succ, column]

/-- With 1/2 of heat from friction in the upper layer. -/
example : energyFlux 1 2 3 column.mass
    (fun k => ((column.heat 1 2 3 1).new 1 k - column.T k) / 1 + if k = 0 then 1 / 2 else 0) rain
    (fun _ => 0) column.givenLiquid column.givenIce 2 = -(1 / 2) - 2 * (1 / 8) := by
  have h := energyFlux_ground (d := column) (cp := 1) (Lv := 2) (Ls := 3) (Lf := 1) (dt := 1) (Pl := rain)
    (Ps := fun _ => 0) one_ne_zero (fun _ _ => one_ne_zero) diag_ne (by norm_num [column]) (by norm_num [column])
    (fun k _ => by simp [column]) (fun _ _ => rfl) (fun _ _ => by norm_num [column]) rfl
    fun k => if k = 0 then 1 / 2 else 0
  rw [ground] at h
  rw [eq_sub_iff_add_eq, h]
  norm_num [sum_range_succ, column]

def wind : DraughtWind ℚ where
  mass _ := 1
  up k := if k = 1 then 1 else 0
  down _ := 0
  windUp _ := 0
  windDown _ := 0
  old k := if k = 0 then 4 else 0

example : fluxFrom wind.mass (fun k => (wind.new 1 k - wind.old k) / 1) 2 = 0 := by
  refine stress_ground (fun _ _ => one_ne_zero) (fun k _ => ?_) rfl rfl rfl rfl
  simp only [wind, DraughtWind.column, ConvectionColumn.diag]
  split_ifs <;> norm_num

/-- Clouds with their tops at the levels 40, 35 and 50. -/
example : [40, 35, 50].foldl mergedTop 1 = 35 := mergedTop_foldl (by norm_num) (by simp)

/-- And with their bases at the levels 50, 55 and 52. -/
example : [50, 55, 52].foldl max 1 = 55 := foldl_max (by norm_num)

/-- At the cloud base 0.1 kg per m² and s rise with 15 g of water per kg, and 5 g of them are left at the top. -/
example : radiationRain (1 / 10 : ℚ) (14 / 1000) (1 / 1000) (5 / 1000) (1 / 2000) = 1 / 1000 := by
  norm_num [radiationRain]

end BjerknesTest.ConvectionOutput

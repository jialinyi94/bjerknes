module

import Bjerknes.Physics.SurfaceBalance
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Examples for the energy balance of the surface
-/

open Bjerknes.Physics Finset

namespace BjerknesTest.SurfaceBalance

/-- A cell with a dry and a wet half in the sun. -/
def cell : SurfaceBalance (Fin 2) ℚ where
  share _ := 1 / 2
  heat _ := 1
  water := ![0, 1]
  air _ := 1
  wet _ := 1
  sat _ := 2
  rise _ := 1
  old _ := 1
  cp _ := 1
  sun _ := 4
  conduct _ := 1
  deep _ := 0
  latent := ![2, 1]
  longwave := -1
  seen := 1
  emit := 1
  slopeS := -1
  baseS := 1
  slopeQ := -1
  baseQ := 1

theorem cell_regular : cell.Regular where
  share _ := by norm_num [cell]
  heat _ := by norm_num [cell]
  water i := by fin_cases i <;> norm_num [cell]
  air _ := by norm_num [cell]
  wet _ := by norm_num [cell]
  rise _ := by norm_num [cell]
  cp _ := by norm_num [cell]
  conduct _ := by norm_num [cell]
  latent i := by fin_cases i <;> norm_num [cell]
  emit := by norm_num [cell]
  slopeS := by norm_num [cell]
  slopeQ := by norm_num [cell]
  close i j _ _ := by fin_cases i <;> fin_cases j <;> norm_num [cell]

theorem cell_cp (i : Fin 2) : cell.cp i ≠ 0 := (cell_regular.cp i).ne'

theorem cell_det : cell.det ≠ 0 := (zero_lt_one.trans_le (SurfaceBalance.one_le_det cell_regular)).ne'

example : cell.det = 7 / 3 := by
  norm_num [SurfaceBalance.det, SurfaceBalance.heatS, SurfaceBalance.heatQ, SurfaceBalance.waterS,
    SurfaceBalance.waterQ, SurfaceBalance.loss, SurfaceBalance.dry, cell, Fin.sum_univ_two]

/-- Over air with the static energy 1 and the water 1, the wet half stays colder. -/
theorem cell_skin : cell.skin 1 1 0 = 5 / 3 ∧ cell.skin 1 1 1 = 5 / 4 := by
  norm_num [SurfaceBalance.skin, SurfaceBalance.energy, SurfaceBalance.gain, SurfaceBalance.loss, SurfaceBalance.dry,
    cell]

theorem cell_balanced (i : Fin 2) : cell.Balanced 1 1 (cell.skin 1 1 i) i :=
  (SurfaceBalance.balanced_iff (cell_cp i) (SurfaceBalance.loss_pos cell_regular i).ne').2 rfl

example : cell.newS = cell.slopeS * cell.meanHeat cell.newS cell.newQ + cell.baseS ∧
    cell.newQ = cell.slopeQ * cell.meanWater cell.newS cell.newQ + cell.baseQ :=
  (SurfaceBalance.new_iff cell_cp cell_det).2 ⟨rfl, rfl⟩

example : ∑ i, cell.share i * cell.tiled 7 (cell.skin 1 1) i = -1 :=
  SurfaceBalance.sum_tiled (by norm_num [cell]) 7 _

/-- The mean skin temperature is 35/24 and the radiation scheme used 1, so the fluxes give the ground 11/24 more than
the heat conducted down. -/
example : ∑ i, cell.share i * (cell.sun i + cell.tiled 7 (cell.skin 1 1) i + cell.heatFlux 1 (cell.skin 1 1 i) i
      + cell.latent i * cell.waterFlux 1 (cell.skin 1 1 i) i) =
    ∑ i, cell.share i * (cell.conduct i * (cell.skin 1 1 i - cell.deep i)) + 11 / 24 := by
  rw [SurfaceBalance.sum_returned (by norm_num [cell]) 7 cell_balanced]
  congr 1
  rw [Fin.sum_univ_two, cell_skin.1, cell_skin.2]
  norm_num [cell]

/-- One layer of air of mass 1, for the static energy and for the water. -/
def layer : HeatDiffusion ℚ where
  mass _ := 1
  mix _ := 0
  lift _ := 0
  air _ := 0
  before _ := 0
  old _ := 1

/-- The mixing of the air and the surface fit together. -/
example : cell.newS = layer.new 0 1 (cell.meanHeat cell.newS cell.newQ) 0 ∧
    cell.newQ = layer.new 0 1 (cell.meanWater cell.newS cell.newQ + 0) 0 := by
  refine SurfaceBalance.new_eq_mixing cell_cp cell_det ?_ ?_ ?_ ?_ <;>
    norm_num [HeatDiffusion.slope, HeatDiffusion.new, Bjerknes.Dynamics.elimination, Bjerknes.Dynamics.backward,
      Bjerknes.Dynamics.forward, Bjerknes.Dynamics.pivot, HeatDiffusion.sub, HeatDiffusion.diag, HeatDiffusion.sup,
      HeatDiffusion.rhs, layer, cell]

/-- A warm wet half that evaporates beside a cold one that sublimates, with almost no radiation and no conduction. -/
def mixed : SurfaceBalance (Fin 2) ℚ :=
  { cell with
    water := 1, rise := ![100, 0], latent := ![1, 2], conduct := 0, emit := 1 / 100, slopeS := -10, slopeQ := -10 }

/-- **Without the condition on the latent heats the determinant can be negative.** -/
example : mixed.det < 0 := by
  norm_num [SurfaceBalance.det, SurfaceBalance.heatS, SurfaceBalance.heatQ, SurfaceBalance.waterS,
    SurfaceBalance.waterQ, SurfaceBalance.loss, SurfaceBalance.dry, mixed, cell, Fin.sum_univ_two]

end BjerknesTest.SurfaceBalance

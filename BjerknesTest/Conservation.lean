module

import Bjerknes.Column.Conservation
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Examples: a two-layer column

Surface pressure is 1000 hPa. The levels are at the top, at 200 hPa and at the surface, and the
top layer keeps a constant pressure depth (`B 1 = 0`), as in OpenIFS.
-/

open Bjerknes.Column Finset

namespace BjerknesTest.Conservation

/-- Coefficients with pressure `top` at the top of the column. -/
def A (top : ℝ) : ℕ → ℝ
  | 0 => top
  | 1 => 20000
  | _ => 0

def B : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- Coefficients for which every level follows the surface, so `B 1 ≠ 0`. -/
noncomputable def Bsigma : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 5
  | _ => 1

theorem increasing {top : ℝ} (h : top < 20000) :
    ∀ i < 2, halfPressure (A top) B 100000 i < halfPressure (A top) B 100000 (i + 1) := by
  intro i hi
  interval_cases i <;> norm_num [halfPressure, A, B, h]

/-- D6 with 1 Pa at the top: its hypotheses hold. -/
example (R phis : ℝ) (T : ℕ → ℝ) :=
  column_energy_identity (n := 2) (R := R) (phis := phis) (T := T) (toppres := 1 / 10)
    (alphaTop := 1) (p := halfPressure (A 1) B 100000) (by norm_num [halfPressure, A, B])
    (increasing (by norm_num))

/-- D6 with zero pressure at the top: its hypotheses hold. -/
example (R phis alphaTop : ℝ) (T : ℕ → ℝ) :=
  column_energy_identity_zero_top (n := 2) (R := R) (phis := phis) (T := T) (toppres := 1 / 10)
    (alphaTop := alphaTop) (p := halfPressure (A 0) B 100000) (by norm_num) (by norm_num)
    (by norm_num [halfPressure, A, B]) (increasing (by norm_num))

/-- With `alphaTop = log 2` the defect really is non-zero, here for `R = 287` and 250 K. -/
example : (1 - Real.log 2) * (287 * 250) * halfPressure (A 0) B 100000 1 ≠ 0 := by
  have : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  have h : 0 < 1 - Real.log 2 := by linarith
  norm_num [halfPressure, A, B, h.ne']

/-- D5 with a pure-pressure top layer: its hypotheses hold for `alphaTop = log 2`. -/
example (R phis : ℝ) (T : ℕ → ℝ) :=
  sum_layerGeopotential_mul_diff_B (n := 2) (R := R) (phis := phis) (T := T) (toppres := 1 / 10)
    (alphaTop := Real.log 2) (ps := 100000) (A := A 0) (B := B) rfl rfl
    (fun i hi => (sub_pos.2 (increasing (by norm_num) i hi)).ne') (by simp [B])

/-- D5 when the top layer follows the surface: its hypotheses hold for `alphaTop = 1`. -/
example (R phis : ℝ) (T : ℕ → ℝ) :=
  sum_layerGeopotential_mul_diff_B (n := 2) (R := R) (phis := phis) (T := T) (toppres := 1 / 10)
    (alphaTop := 1) (ps := 100000) (A := fun _ => 0) (B := Bsigma) rfl rfl
    (fun i hi => by interval_cases i <;> norm_num [diff, halfPressure, Bsigma]) (by simp)

end BjerknesTest.Conservation

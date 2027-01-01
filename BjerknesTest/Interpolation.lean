module

import Bjerknes.Advection.Interpolation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Examples for the interpolation of the semi-Lagrangian scheme
-/

open Bjerknes.Advection Polynomial

namespace BjerknesTest.Interpolation

/-- Weights half way between two of four equally spaced points: `-1/16, 9/16, 9/16, -1/16`. -/
example : cubicWeight ![0, 1, 2, 3] (3 / 2 : ℝ) = ![9 / 16, 9 / 16, -1 / 16] := by
  funext i
  fin_cases i <;> norm_num [cubicWeight]

/-- A departure point in the middle of its grid box, on a regular grid. -/
noncomputable def middle : HorizontalWeights ℝ := pointWeights ![0, 1, 2, 3] 0 1 (3 / 2) (1 / 2)

/-- Cloud water that is not negative at the eight inner points stays so, whatever the values farther away. -/
example (f : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc 0 (1 / 50)) :
    limitInner f (full unlimited unlimited middle (cubicWeight ![0, 1, 2, 3] (3 / 2)) f) ∈ Set.Icc 0 (1 / 50) :=
  limitInner_mem hf _

/-- The same with the limiters inside. -/
example (f : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc 0 (1 / 50)) :
    full limit limit middle (cubicWeight ![0, 1, 2, 3] (3 / 2)) f ∈ Set.Icc 0 (1 / 50) :=
  full_limit_mem _ _ hf

/-- **With the limiter in the horizontal only a new maximum appears.** The field is the same everywhere on a level, and
is 0, 1, 1, 0 on the four levels. The result is 9/8. By default wind is interpolated in this way. -/
example : full limit unlimited middle (cubicWeight ![0, 1, 2, 3] (3 / 2)) (fun k _ _ => ![0, 1, 1, 0] k) = 9 / 8 := by
  norm_num [full, horizontal, bilinear, limit, unlimited, linear, weightedValue, cubicWeight, Matrix.cons_val]

/-- Linear interpolation at the same point needs no limiter. -/
example (f : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc 0 (1 / 50)) : trilinear middle (1 / 2) f ∈ Set.Icc 0 (1 / 50) :=
  trilinear_mem (by norm_num) (by norm_num [middle, pointWeights]) (by norm_num [middle, pointWeights])
    (by norm_num [middle, pointWeights]) hf

/-! ### A reduced grid: rows at unequal distances, with a different spacing on each, and unequal levels

The longitudes from 1/2 to 2/3 lie between the inner points of every row. -/

noncomputable def lat : Fin 4 → ℝ := ![4, 3, 1, 0]
noncomputable def west : Fin 4 → ℝ := ![0, 1 / 2, 1 / 3, 1 / 2]
noncomputable def step : Fin 4 → ℝ := ![1, 1 / 2, 1 / 3, 1 / 4]
noncomputable def lev : Fin 4 → ℝ := ![1, 2, 4, 8]

theorem lat_anti : StrictAnti lat := Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i <;> norm_num [lat]
theorem lev_mono : StrictMono lev := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num [lev]
theorem step_ne (j : Fin 4) : step j ≠ 0 := by fin_cases j <;> norm_num [step]

example : 0 ≤ cubicWeight lat 2 0 ∧ 0 ≤ cubicWeight lat 2 1 ∧ cubicWeight lat 2 2 ≤ 0 ∧
    1 - ∑ i, cubicWeight lat 2 i ≤ 0 :=
  cubicWeight_signs (.inr lat_anti) (by norm_num [lat, Set.mem_uIcc])

/-- `θ³ + θ² l` on twelve points. -/
example (θ l : ℝ) : horizontal unlimited (pointWeights lat west step θ l)
    (fun j i => lat j ^ 3 + lat j ^ 2 * (west j + ((i : ℕ) - 1) * step j)) = θ ^ 3 + θ ^ 2 * l := by
  have h := horizontal_eval (west := west) (θ := θ) (l := l) lat_anti.injective step_ne (p := X ^ 3) (r := X ^ 2)
    (by compute_degree) (by compute_degree!)
  simpa only [eval_pow, eval_X] using h

/-- `η³ + η² θ + η l + θ l` on 32 points. -/
example (η θ l : ℝ) : full unlimited unlimited (pointWeights lat west step θ l) (cubicWeight lev η)
    (fun k j i => lev k ^ 3 + lev k ^ 2 * lat j + (lev k + 1 * lat j) * (west j + ((i : ℕ) - 1) * step j))
      = η ^ 3 + η ^ 2 * θ + (η + 1 * θ) * l := by
  have h := full_eval (west := west) (θ := θ) (l := l) lev_mono.injective lat_anti.injective step_ne η (p := X ^ 3)
    (q := X ^ 2) (r := X) (s := 1) (by compute_degree) (by compute_degree!) (by compute_degree!) (by compute_degree!)
  simpa only [eval_pow, eval_X, eval_one] using h

/-- `η θ l` on eight points. -/
example (η θ l : ℝ) : trilinear (pointWeights lat west step θ l) ((η - lev 1) / (lev 2 - lev 1))
    (fun k j i => 0 + 0 * lat j + (0 + lev k * lat j) * (west j + ((i : ℕ) - 1) * step j))
      = 0 + 0 * θ + (0 + η * θ) * l := by
  have h := trilinear_eval (west := west) (θ := θ) (l := l) (lev_mono.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    lat_anti.injective step_ne η (p := 0) (q := 0) (r := 0) (s := X) (by compute_degree!) (by compute_degree!)
    (by compute_degree!) (by compute_degree)
  simpa only [eval_zero, eval_X] using h

end BjerknesTest.Interpolation

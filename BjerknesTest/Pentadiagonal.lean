module

import Bjerknes.Dynamics.Pentadiagonal

/-!
# Examples: elimination and the pentadiagonal solver
-/

open Bjerknes.Dynamics Finset

namespace BjerknesTest.Pentadiagonal

/-- Three rows: `2 x₀ + x₁ = 1`, `x₀ + 2 x₁ + x₂ = 0`, `x₁ + 2 x₂ = 1` has the solution `1, -1, 1`. -/
example : (List.range 3).map (elimination (K := ℚ) (fun _ => 1) (fun _ => 2) (fun _ => 1)
    (fun j => if j = 1 then 0 else 1) 2) = [1, -1, 1] := by
  norm_num [List.range_succ, elimination, backward, forward, pivot]

/-- The condition on the pivots is needed. The system `x₁ = 1`, `x₀ = 0` has a solution, but its first
pivot is zero and elimination without exchange of rows does not find it. -/
example : ¬ IsRow (K := ℚ) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun j => if j = 0 then 1 else 0) 1
    (elimination (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun j => if j = 0 then 1 else 0) 1) 0 := by
  norm_num [IsRow, elimination, backward, forward, pivot]

/-- `simplico_solves` applies for the eigenvalue 1, unit radius and time step, any rotation, zonal
wavenumber, truncation and right-hand side. -/
example (f : ℝ) (m N : ℕ) (y : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc (max m 1) N) :
    let c (n : ℕ) : ℝ := -(n * (n + 1))
    let x := simplico f m N c 1 y
    rotation f m n * x n + coupling f m N (fun j => coupling f m N x j / rotation f m j) n
      - c n * ((1 : ℝ) * x n) = y n :=
  simplico_solves (fun n => by
    have : (0 : ℝ) ≤ n * (n + 1) := by positivity
    linarith) y hn

/-- The condition on the eigenvalue is needed. With `-1/2` and no rotation the pivot is zero, and the
result does not satisfy the equation. -/
example : ¬ (let c (n : ℕ) : ℝ := -(n * (n + 1))
    let x := simplico 0 1 1 c (-1 / 2) (fun _ => 1)
    rotation 0 1 1 * x 1 + coupling 0 1 1 (fun j => coupling 0 1 1 x j / rotation 0 1 j) 1
      - c 1 * (((-1 / 2 : ℝ) : ℂ) * x 1) = 1) := by
  norm_num [simplico, solveChains, elimination, backward, forward, pivot, chainDiag, rotation,
    coriolisAlpha, coupling, couple]

end BjerknesTest.Pentadiagonal

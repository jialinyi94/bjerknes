module

import Bjerknes.Advection.Search
import Bjerknes.Spectral.GaussianBounds

/-!
# Examples for the search for the points around a departure point
-/

open Bjerknes.Advection
open scoped Real

namespace BjerknesTest.Search

/-- Gaussian latitudes of a grid with `N` rows, and the rows beyond the poles. -/
noncomputable def rows (N : ℕ) (j : ℤ) : ℝ :=
  let row (j : ℤ) : ℝ := if h : (j - 1).toNat < N then Real.arcsin (Bjerknes.Spectral.latitude N ⟨_, h⟩) else 0
  if j < 1 then π - row 1 else if (N : ℤ) < j then -π - row N else row j

/-- **All hypotheses together:** on every Gaussian grid, every latitude lies between the row found and the next one. -/
example {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2)) :
    let j := rowBefore ((4 * N + 2) / (4 * π)) (π / 2) (rows N) θ
    j ∈ Set.Icc 0 (N : ℤ) ∧ θ ≤ rows N j ∧ rows N (j + 1) < θ := by
  refine rowBefore_gaussian hN (fun j => ?_) ?_ ?_ hθ
  · have : ¬((j : ℕ) : ℤ) + 1 < 1 := by omega
    have : ¬(N : ℤ) < ((j : ℕ) : ℤ) + 1 := by omega
    simp [rows, *]
  · have : ¬(N : ℤ) < 1 := by omega
    simp [rows, this]
  · have : ¬(N : ℤ) + 1 < 1 := by omega
    have : ¬(N : ℤ) < 1 := by omega
    simp [rows, *]

/-- Three levels, at 1/10, 3/10 and 7/10. -/
def levels : ℕ → ℚ := ![0, 1 / 10, 3 / 10, 7 / 10, 1] ∘ Fin.ofNat 5

/-- The table for steps of 1/5. For a point at 7/20 it gives level 1, and the correction gives level 2. -/
example : (List.range 4).map (levelTable (1 / 5) levels 3) = [1, 1, 2, 2]
    ∧ levelBefore (1 / 5) levels 3 (levelTable (1 / 5) levels 3) (7 / 20) = 2
    ∧ levelBefore (1 / 5) levels 3 (levelTable (1 / 5) levels 3) (1 / 4) = 1 := by
  decide +kernel

/-- Four levels, at 1/10, 2/10, 3/10 and 9/10. -/
def thinLevels : ℕ → ℚ := ![0, 1 / 10, 2 / 10, 3 / 10, 9 / 10, 1] ∘ Fin.ofNat 6

/-- **With steps that are larger than a layer one correction is not enough.** The point at 4/10 lies below level 3, but
the result is level 2. -/
example : levelBefore (1 / 2) thinLevels 4 (levelTable (1 / 2) thinLevels 4) (4 / 10) = 2 := by
  decide +kernel

/-- Half levels at 0, 1/5, 2/5 and 1, and full levels half-way between them. -/
noncomputable def halfLevels : ℕ → ℝ := ![0, 1 / 5, 2 / 5, 1] ∘ Fin.ofNat 4

/-- **All hypotheses together:** with the table of the program the layer is the right one for every point. -/
example {η : ℝ} (hη : 0 ≤ η) :
    let eta := fun k => (halfLevels (k - 1) + halfLevels k) / 2
    let c := 1 / (tableSize (1 / 5 : ℝ) : ℝ)
    let k := levelBefore c eta 3 (levelTable c eta 3) η
    k ∈ Set.Icc 1 2 ∧ (k = 1 ∨ eta k ≤ η) ∧ (k = 2 ∨ η ≤ eta (k + 1)) := by
  refine levelBefore_program (by norm_num) (by norm_num) (by simp [halfLevels]) (fun k hk => ?_) (fun _ _ => rfl) hη
  interval_cases k <;> norm_num [halfLevels, Fin.ofNat]

/-- On a row with five points no point is half a turn away from the first one. -/
example : ¬∃ k : ℤ, (k : ℝ) * (2 * π / 5) = π := by
  rintro ⟨k, h⟩
  have : (k : ℝ) * 2 = 5 := by
    have := Real.pi_ne_zero
    field_simp at h
    linarith
  have : k * 2 = 5 := by exact_mod_cast this
  omega

end BjerknesTest.Search

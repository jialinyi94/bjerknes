module

import Bjerknes.Physics.MixingStrength
import Mathlib.Tactic.NormNum

/-!
# Examples for the strength of turbulent mixing

With the constants of the program: `κ = 0.4`, and 150 m for the longest mixing length in unstable air.
-/

open Bjerknes.Physics Filter Real Topology

namespace BjerknesTest.MixingStrength

example : 0 < stableH 1 ∧ stableH 1 ≤ stableM 1 ∧ stableM 1 ≤ 1 :=
  ⟨stableH_pos zero_le_one, stableH_le_stableM zero_le_one, stableM_le_one zero_le_one⟩

/-- For `R = -15/16` the wind is mixed 4 times and heat 8 times as much as for `R = 0`. -/
example : unstableM (-15 / 16) = 4 ∧ unstableH (-15 / 16) = 8 := by
  have h₁ : √(1 - 16 * (-15 / 16 : ℝ)) = 4 := by
    rw [show 1 - 16 * (-15 / 16 : ℝ) = 4 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have h₂ : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  rw [unstableM_eq (by norm_num), unstableH_eq (by norm_num), h₁, h₂]
  norm_num

example : 1 ≤ unstableM (-1) ∧ unstableM (-1) ≤ unstableH (-1) :=
  ⟨one_le_unstableM (by norm_num), unstableM_le_unstableH (by norm_num)⟩

/-- At 75 m the mixing length is 25 m with the longest length 150 m, and 15 m with 30 m. -/
theorem lengths : mixingLength 0.4 75 150 = 25 ∧ mixingLength 0.4 75 30 = 15 := by
  norm_num [mixingLength]

example : mixingLength 0.4 75 150 < min (0.4 * 75) 150 :=
  mixingLength_lt (by norm_num) (by norm_num) (by norm_num)

/-- **75 m above the ground, with a low boundary layer, the diffusivity falls to 9/25 when the air becomes stable.** -/
example : Tendsto (fun R ↦ localStrength stableM unstableM 0.4 150 0 0.01 R 75 75) (𝓝[>] 0)
    (𝓝 (9 / 25 * localStrength stableM unstableM 0.4 150 0 0.01 0 75 75)) := by
  have h := localStrength_tendsto (F := stableM) (F' := unstableM) (κ := 0.4) (Λ := 150) (h := 0) (S := 0.01)
    (z := 75) (z' := 75) (by norm_num) (by norm_num) (by norm_num) stableM_tendsto
    (by rw [unstableM_eq le_rfl]; norm_num)
  have hl : stableLength 0 75 = 30 := by norm_num [stableLength]
  rw [hl, lengths.1, lengths.2] at h
  norm_num at h ⊢
  exact h

/-- In a stable boundary layer of 2000 m the longest length is 200 m, so there the diffusivity rises. -/
example : mixingLength 0.4 75 150 < mixingLength 0.4 75 (stableLength 2000 75) := by
  rw [mixingLength_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num [stableLength])]
  norm_num [stableLength]

example : Tendsto stableH (𝓝[>] 0) (𝓝 1) := stableH_tendsto

example : 0 ≤ localStrength stableH unstableH 0.4 150 500 0.01 (-1) 75 75 :=
  localStrength_nonneg (by norm_num) (fun _ h => (stableH_pos h).le)
    fun _ h => zero_le_one.trans ((one_le_unstableM h).trans (unstableM_le_unstableH h))

/-- A mixed layer of 1000 m over warm ground, with `L` computed from the flux -0.1 K m/s. -/
example : surfaceStrength 0.4 15 0.3 (obukhov 0.4 9.8 1e-14 0.3 300 (-0.1)) 500 (mixedShape 500 1000) ≤
    surfaceStrength 0.4 39 0.3 (obukhov 0.4 9.8 1e-14 0.3 300 (-0.1)) 500 (mixedShape 500 1000) :=
  surfaceStrength_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (obukhov_neg (by norm_num) (by norm_num))
    (by norm_num) (mixedShape_nonneg (by norm_num))

example : 0 ≤ surfaceStrength 0.4 15 0.3 (obukhov 0.4 9.8 1e-14 0.3 300 (-0.1)) 500 (mixedShapeCloud 500 1000 800) :=
  surfaceStrength_nonneg (by norm_num) (by norm_num) (by norm_num) (obukhov_neg (by norm_num) (by norm_num))
    (by norm_num) (mixedShapeCloud_nonneg (by norm_num))

example : 0 ≤ cloudStrength 0.4 9.8 290 0.05 1000 500 :=
  cloudStrength_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Two layers that cool at 0.0001 and 0.0002 K/s, the lower one 300 m thick. -/
example : cloudCooling (-0.0001) (-0.0002) 300 = 0.06 ∧ 0 ≤ cloudCooling 0.0001 0.0002 300 :=
  ⟨by norm_num [cloudCooling], cloudCooling_nonneg _ _ _⟩

/-- Dry layers of the same temperature 100 m apart still have a jump. -/
example : topJump 1000 0.6 (9.8 * 100) 0 280 280 = 0.98 := by norm_num [topJump]

/-- A flux of 0.1 K m/s from the ground, layers 100 m apart and a jump of 2 K give 1 m² per s at the top. -/
example : topStrength (-0.1) 0 100 2 = 1 := by norm_num [topStrength]

example : 0 ≤ mixingCoefficient 9.8 287 90000 980 290 291 1 :=
  mixingCoefficient_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end BjerknesTest.MixingStrength

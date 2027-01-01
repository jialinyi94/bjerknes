module

import Bjerknes.Spectral.Wind

/-!
# Examples for wind, vorticity and divergence
-/

open Bjerknes.Spectral Finset

namespace BjerknesTest.Wind

/-- T21 on 32 rows: vorticity of wavenumber 5 comes back from the wind, for every field within the truncation. -/
example (ζ δ : ℕ → ℂ) (hζ : ∀ n, 21 < n → ζ n = 0) (hδ : ∀ n, 21 < n → δ n = 0) :
    vorticity 5 (windCoefficients 5 16 6371229 (windOnGrid 5 21 16 6371229 (zonalWind 5 6371229 ζ δ)))
      (windCoefficients 5 16 6371229 (windOnGrid 5 21 16 6371229 (meridionalWind 5 6371229 ζ δ))) 12 = ζ 12 :=
  vorticity_windOnGrid (by norm_num) (by norm_num) hζ hδ (by decide)

/-- Solid rotation: vorticity only in `m = 0`, `n = 1` gives zonal wind in `n = 0` and `n = 2`. On the unit
sphere the coefficient for `n = 0` is `ε 0 1 = 1 / √3`. -/
example : zonalWind 0 1 (Pi.single 1 1) 0 0 = (√(1 / 3) : ℝ) := by
  norm_num [zonalWind, inverseLaplacian, epsilon]
  ring

example : meridionalWind 0 1 (Pi.single 1 1) 0 = 0 := by
  funext n
  simp [meridionalWind]

/-- A global mean of the vorticity gives no wind, so it cannot come back. -/
example : zonalWind 0 1 (Pi.single 0 1) 0 = 0 := by
  funext n
  rcases n with _ | _ | n <;> simp [zonalWind, inverseLaplacian]

end BjerknesTest.Wind

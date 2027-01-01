module

import Bjerknes.Spectral.SphericalTransform

/-!
# Examples for the transform of a whole field
-/

open Bjerknes.Spectral

namespace BjerknesTest.SphericalTransform

/-- T21 on 32 rows of 64 points, the grid of the dry step. -/
example (x : ℕ → ℕ → ℂ) (h : ∀ n, (x 0 n).im = 0) :
    toSpectral (toGrid (H := 16) 21 (fun _ => 64) x) 5 12 = x 5 12 :=
  toSpectral_toGrid h (by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)

/-- The same grid, for the wind. -/
example (ζ δ : ℕ → ℕ → ℂ) (hζ0 : ∀ n, (ζ 0 n).im = 0) (hδ0 : ∀ n, (δ 0 n).im = 0)
    (hζ : ∀ m n, 21 < n → ζ m n = 0) (hδ : ∀ m n, 21 < n → δ m n = 0) :
    vorticity 5 (toSpectralWind 6371229 (toGridWind (H := 16) 21 (fun _ => 64) 6371229
        fun m => zonalWind m 6371229 (ζ m) (δ m)) 5)
      (toSpectralWind 6371229 (toGridWind (H := 16) 21 (fun _ => 64) 6371229
        fun m => meridionalWind m 6371229 (ζ m) (δ m)) 5) 12 = ζ 5 12 :=
  (vorticity_divergence_toGridWind (by norm_num) hζ0 hδ0 hζ hδ (by norm_num) (fun _ => by norm_num) (by norm_num)
    (by norm_num)).1

/-- With `2 M` points on a row it fails. On 2 points `sin` of longitude is zero at both, so wavenumber 1 with an
imaginary coefficient does not come back. -/
example : fourierAnalysis (fun i : Fin 2 => fourierSynthesis 1 (Pi.single 1 Complex.I) (longitude 2 i)) 1 = 0 := by
  simp [fourierAnalysis, fourierSynthesis, longitude, Fin.sum_univ_two, Complex.exp_re, Complex.exp_im]

end BjerknesTest.SphericalTransform

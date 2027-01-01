module

import Bjerknes.Dynamics.Diffusion

/-!
# Examples for diffusion, filter and friction
-/

open Bjerknes.Dynamics

namespace BjerknesTest.Diffusion

/-- A wave is halved, the zonal mean is unchanged. -/
example : diffuse 3 900 (1 / 900) 2 = 1 ∧ diffuse 0 900 (1 / 900) 2 = 2 := by
  norm_num [diffuse]

/-- Temperature itself can grow: a wave in surface pressure puts one into temperature. So the bound holds
only for `T - c q`. -/
example : ¬ ∀ c q T : ℝ, |diffuseTemperature 1 1 1 c q T| ≤ |T| := fun h => by
  have := h 1 1 0
  norm_num [diffuseTemperature] at this

/-- The hypotheses of `hasDerivAt_referenceTemperature` hold at the surface of the standard atmosphere,
for every exponent. There the correction is `288.15 α`. -/
example (α : ℝ) : HasDerivAt (referenceTemperature 288.15 101325 α 0 1) (288.15 * α) (Real.log 101325) := by
  have h := hasDerivAt_referenceTemperature (Ts := 288.15) (p₀ := 101325) (α := α) (A := 0) (B := 1)
    (by norm_num) (by norm_num)
  refine h.congr_deriv ?_
  norm_num [levelCorrection]
  ring

/-- There `RCORDIT` is not cut off. -/
example (α : ℝ) : temperatureCorrection 288.15 216.65 101325 α 0 1 = levelCorrection 288.15 101325 α 0 1 := by
  norm_num [temperatureCorrection]

/-- All hypotheses of `coefficient_mono` and `coefficient_nonneg` hold for the divergence at level 1 of 137
on a linear grid of truncation 255 with a time step of 1800 s. -/
example (p : ℕ → ℝ) (n : ℕ) (hn : n ≤ 255) :
    let K := coefficient True 255 255 1800 (timeScale 255) (spongeStrength True 137 p 1 - spongeLimit True)
      (extraDivergence True 137 255 14 1)
    0 ≤ K 0 ∧ K 0 ≤ K n := by
  have hs := sub_nonneg.2 (spongeLimit_le True 137 p 1)
  have he := extraDivergence_mono True 137 255 14 1
  exact ⟨coefficient_nonneg (by norm_num) (by positivity) hs
      (fun k => (extraDivergence_zero True 137 255 14 1).ge.trans (he k.zero_le)) 0,
    coefficient_mono (by norm_num) (by positivity) hs he n.zero_le hn⟩

/-- The two parts together: with the coefficient of the program no wave of the divergence grows, on any grid
and at any level. -/
example (linear high : Prop) [Decidable linear] [Decidable high] (L N M m j n : ℕ) (k : ℝ) (p : ℕ → ℝ)
    (x : ℝ) :
    let K := coefficient linear N M 1800 (timeScale N) (spongeStrength high L p j - spongeLimit high)
      (extraDivergence high L M k j) n
    |diffuse m 1800 K x| ≤ |x| :=
  abs_diffuse_le (mul_nonneg (by norm_num) (coefficient_nonneg (by norm_num) (by positivity)
    (sub_nonneg.2 (spongeLimit_le high L p j))
    (fun i => (extraDivergence_zero high L M k j).ge.trans (extraDivergence_mono high L M k j i.zero_le)) n)) x

/-- At truncation 21 the filter is strongest at a wavenumber below 21. -/
example : ∃ n < 21, (∀ k, filter 21 n ≤ filter 21 k) ∧ filter 21 n < filter 21 21 :=
  let ⟨n, h, _, h', h''⟩ := filter_strongest (N := 21) (by norm_num)
  ⟨n, h, h', h''⟩

example : 0 < friction 1800 (frictionRate 10 50) (1 / 2) ∧ friction 1800 (frictionRate 10 50) (1 / 2) ≤ 1 :=
  friction_mem (by norm_num) (frictionRate_nonneg 10 50)

end BjerknesTest.Diffusion

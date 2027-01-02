module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Drag of small hills

`VDFTOFDC` (`arpifs/phys_ec/vdftofdc.F90`, CY48R1.1) computes how fast small hills, which the grid does not resolve,
slow the wind by turbulence. The result is the coefficient `hills` in `WindDiffusion.lean`. It grows with the square
of the standard deviation of the height of the hills, and with the speed of the wind above 0.1 m/s. This is an
empirical formula. Nothing here says that it is right.
* `hillDrag_nonneg`: **the drag never speeds up the wind**, which `WindDiffusion.lean` assumes.
* `hillDrag_le`: **at the same speed the drag is not stronger higher up.**
* `hillDrag_sq`: hills twice as high slow the wind four times as fast.

The program sets the drag to zero above 5000 m. It writes the constants in single precision, so they differ from the
decimal numbers here by up to 6e-8 of their value. Some of them are exponents, and the drag differs by about 3e-7. At
the height 0 the power of `z` is infinite in the program and 0 in Lean; the layers are higher.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

/-- `ZFACT2` for `α = RTOFDALPHA`, 24 by default. -/
noncomputable def hillFactor (α : ℝ) : ℝ :=
  α * 0.005 * 0.6 * 2.109 * (0.003 ^ (-1.9 + 2.8 : ℝ) / (0.00102 * 0.00035 ^ (-1.9 : ℝ)))

/-- `PTOFDC`. `σ` is the standard deviation of the height of the hills, `least` is `REPDU2`, `u` and `v` are the wind
and `z` is the height above the ground. -/
noncomputable def hillDrag (α σ least u v z : ℝ) : ℝ :=
  if z ≤ 5000 then
    hillFactor α * σ ^ 2 * √(max least (u ^ 2 + v ^ 2)) * exp (-(z / 1500) ^ (1.5 : ℝ)) * z ^ (-1.2 : ℝ)
  else 0

theorem hillFactor_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ hillFactor α := by
  unfold hillFactor; positivity

theorem hillDrag_nonneg {α σ least u v z : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z) : 0 ≤ hillDrag α σ least u v z := by
  have := hillFactor_nonneg hα
  unfold hillDrag
  split_ifs <;> positivity

theorem hillDrag_le {α σ least u v z z' : ℝ} (hα : 0 ≤ α) (hz : 0 < z) (h : z ≤ z') :
    hillDrag α σ least u v z' ≤ hillDrag α σ least u v z := by
  have h₀ := hillFactor_nonneg hα
  by_cases h' : z' ≤ 5000
  · rw [hillDrag, hillDrag, ite_eq_left h', ite_eq_left (h.trans h')]
    have h₁ : z' ^ (-1.2 : ℝ) ≤ z ^ (-1.2 : ℝ) := rpow_le_rpow_of_nonpos hz h (by norm_num)
    have h₂ : exp (-(z' / 1500) ^ (1.5 : ℝ)) ≤ exp (-(z / 1500) ^ (1.5 : ℝ)) :=
      exp_le_exp.2 (neg_le_neg (rpow_le_rpow (by positivity) (by gcongr) (by norm_num)))
    have h₃ := rpow_nonneg (hz.le.trans h) (-1.2 : ℝ)
    gcongr
  · rw [hillDrag, ite_eq_right h']
    exact hillDrag_nonneg hα hz.le

theorem hillDrag_sq (α σ least u v z c : ℝ) : hillDrag α (c * σ) least u v z = c ^ 2 * hillDrag α σ least u v z := by
  unfold hillDrag
  split_ifs <;> ring

end Bjerknes.Physics

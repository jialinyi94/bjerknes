module

import Bjerknes.Advection.DeparturePoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Examples for winds on the sphere and the departure point
-/

open Bjerknes.Advection Real InnerProductSpace

namespace BjerknesTest.DeparturePoint

/-- The direction of `(0, -1, 0)` has longitude 270 degrees, not -90 degrees. -/
example : lonOf !₂[0, -1, 0] = 3 * π / 2 := by
  have h : Complex.arg ⟨0, -1⟩ = -(π / 2) := by
    rw [show (⟨0, -1⟩ : ℂ) = -Complex.I by apply Complex.ext <;> simp, Complex.arg_neg_I]
  simp only [lonOf, Matrix.cons_val, h]
  rw [ite_eq_left (by linarith [pi_pos])]
  ring

/-- **For a parcel that crosses the pole the program reverses both wind components.** -/
example {θ : ℝ} (h : sin θ ≠ 0) : turnCos 0 θ π θ = -1 ∧ turnSin 0 θ π θ = 0 := by
  have e := sin_sq_add_cos_sq θ
  constructor
  · rw [turnCos, div_eq_iff]
    · simp; linarith
    · simp only [zero_sub, cos_neg, cos_pi]
      have : 0 < sin θ ^ 2 := by positivity
      nlinarith
  · simp [turnSin]

/-- The vertical wind changes direction, but is so slow that about 90 per cent of the extrapolation remain. -/
example : switch 1e-8 (-3e-8) ∈ Set.Icc 0.85 0.91 := switch_small (by norm_num [abs_le])

/-- For faster winds that change direction the extrapolation is switched off. -/
example : switch 1e-6 (-1e-6) < 1 / 100 := by
  rw [switch_eq]
  have := add_one_le_exp (-2 * (1e14 * ((1e-6 : ℝ) * -1e-6 + 1e-14)))
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  norm_num at this ⊢
  linarith

/-- Half a time step of 225 s, winds up to 100 m/s on the Earth, and a wind gradient of 2e-4 per second: an iteration
reduces the error by a factor of more than 20. -/
example : rate 225 (100 / 6371000) 2e-4 < 1 / 20 := by norm_num [rate]

theorem rotationWind_sub (Ω : ℝ) (x y : Space) : rotationWind Ω x - rotationWind Ω y = rotationWind Ω (x - y) := by
  ext i
  fin_cases i <;> simp [rotationWind] <;> ring

theorem norm_rotationWind_le {Ω : ℝ} (hΩ : 0 ≤ Ω) (x : Space) : ‖rotationWind Ω x‖ ≤ Ω * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_space, norm_sq_space]
  simp only [rotationWind, PiLp.toLp_apply, Matrix.cons_val]
  nlinarith [mul_nonneg (sq_nonneg Ω) (sq_nonneg (x 2))]

/-- **All hypotheses together, for air in rotation:** the iteration finds the exact rotation, and the error becomes
at least 19 times smaller each time. -/
example (l θ : ℝ) (D : Space × ℝ) (hD : D ∈ shell Space 0 1) (n : ℕ) :
    dist ((departureStep 1 0 1 (position l θ) (rotationWind (1 / 20) (position l θ)) (1 / 2) 0
        (fun D => rotationWind (1 / 20) D.1) fun _ => 0)^[n] D) (position (l - 2 * arctan (1 / 20)) θ, 1 / 2)
      ≤ (1 / 19) ^ n * dist D (position (l - 2 * arctan (1 / 20)) θ, 1 / 2) := by
  have tangent : ⟪position l θ, rotationWind (1 / 20) (position l θ)⟫_ℝ = 0 := by
    rw [rotationWind_position, windVector_tangent]
  have r : rate 1 (1 / 20) (1 / 20) = 1 / 19 := by norm_num [rate]
  obtain ⟨P, -, -, unique, error⟩ := departure_unique (h := 1) (U := 1 / 20) (L := 1 / 20) (lo := 0) (hi := 1)
    (η := 1 / 2) (w := 0) (Vd := fun D => rotationWind (1 / 20) D.1) (wd := fun _ => 0) zero_le_one (by norm_num)
    (by norm_num) (by norm_num) (by rw [r]; norm_num) (norm_position l θ) tangent zero_le_one
    (fun D hD => (norm_rotationWind_le (by norm_num) _).trans (by rw [mem_sphere_zero_iff_norm.1 hD.1, mul_one]))
    (fun D _ D' _ => by
      rw [rotationWind_sub]
      refine (norm_rotationWind_le (by norm_num) _).trans ?_
      rw [← dist_eq_norm]
      gcongr
      exact le_max_left _ _)
    (fun D _ D' _ => by simp)
  have e := departure_rotation 1 (1 / 20) l θ
  simp only [one_mul] at e
  rw [unique (position (l - 2 * arctan (1 / 20)) θ, 1 / 2)
    ⟨by simpa using norm_position _ _, by norm_num, by norm_num⟩ ?_]
  · rw [← r]; exact error D hD n
  · simp only [departureStep, one_smul, one_mul] at e ⊢
    rw [e, norm_position]
    norm_num

/-- **The starting point after a change of direction of the vertical wind**: the saved point in the horizontal, and a full
step back in the vertical. Without such a change the saved coordinate is used. -/
example (R V P : Space) :
    startPoint (1 / 2) 0 1 R V (1 / 2) (1 / 10) (-1 / 10) (some (P, 3 / 10)) = (P, 2 / 5)
      ∧ startPoint (1 / 2) 0 1 R V (1 / 2) (1 / 10) (1 / 10) (some (P, 3 / 10)) = (P, 3 / 10) := by
  constructor <;> norm_num [startPoint, eulerPoint]

end BjerknesTest.DeparturePoint

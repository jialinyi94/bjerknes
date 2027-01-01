module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Points and winds on the sphere in Cartesian coordinates

By default OpenIFS finds departure points in Cartesian coordinates with the origin at the centre of the Earth
(`arpifs/adiab/`, CY48R1.1; *IFS Documentation – Cy48r1, Part III*, 3.2.3). `LAVENT` turns the eastward and northward
wind into a vector, and `LARMES_XYZ` turns the result back into longitude and latitude. Here the radius is one, so winds
are divided by the radius of the Earth.

* `windVector_tangent`, `norm_windVector`: the vector is tangent to the sphere and has the length of the wind.
* `position_lonOf_latOf`: the longitude and latitude that the program computes belong to the point of the sphere in the
  direction of the vector, also at the poles.
* `windVector_turn`: with the two numbers `turnCos` and `turnSin` the program turns the wind at the departure point into
  the wind at the arrival point. This is **the shortest rotation that takes one point to the other**, along a great
  circle. It keeps the speed (`turn_sq`).
-/

@[expose] public section

namespace Bjerknes.Advection

open Real InnerProductSpace

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point at longitude `l` and latitude `θ`. -/
noncomputable def position (l θ : ℝ) : Space := !₂[cos θ * cos l, cos θ * sin l, sin θ]

/-- `LAVENT`: the vector of the wind with eastward part `u` and northward part `v`. -/
noncomputable def windVector (l θ u v : ℝ) : Space :=
  !₂[-u * sin l - v * cos l * sin θ, u * cos l - v * sin l * sin θ, v * cos θ]

/-- `LARMES_XYZ`: the longitude of a vector, from 0 to `2 * π`. -/
noncomputable def lonOf (y : Space) : ℝ :=
  let l := Complex.arg ⟨y 0, y 1⟩
  if l < 0 then 2 * π + l else l

/-- `LARMES_XYZ`: the latitude of a vector. -/
noncomputable def latOf (y : Space) : ℝ := arcsin (y 2 / ‖y‖)

/-- `LARMES_XYZ`, `RQX`: the cosine of the angle by which the wind turns between departure point (`lD`, `θD`) and
arrival point (`lA`, `θA`). -/
noncomputable def turnCos (lA θA lD θD : ℝ) : ℝ :=
  (cos (lA - lD) + (cos θA * cos θD + sin θA * sin θD * cos (lA - lD)))
    / (1 + (sin θA * sin θD + cos θA * cos θD * cos (lA - lD)))

/-- `RQY`: the sine of this angle. -/
noncomputable def turnSin (lA θA lD θD : ℝ) : ℝ :=
  (sin θD * sin (lA - lD) - -sin θA * sin (lA - lD))
    / (1 + (sin θA * sin θD + cos θA * cos θD * cos (lA - lD)))

theorem norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem inner_space (x y : Space) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem norm_position (l θ : ℝ) : ‖position l θ‖ = 1 := by
  have h : ‖position l θ‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    simp only [position, PiLp.toLp_apply, Matrix.cons_val]
    grind [sin_sq_add_cos_sq l, sin_sq_add_cos_sq θ]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- **The wind is tangent to the sphere.** -/
theorem windVector_tangent (l θ u v : ℝ) : ⟪position l θ, windVector l θ u v⟫_ℝ = 0 := by
  rw [inner_space]
  simp only [position, windVector, PiLp.toLp_apply, Matrix.cons_val]
  grind [sin_sq_add_cos_sq l]

/-- **Its length is the wind speed.** -/
theorem norm_windVector (l θ u v : ℝ) : ‖windVector l θ u v‖ = √(u ^ 2 + v ^ 2) := by
  rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq, norm_sq_space]
  simp only [windVector, PiLp.toLp_apply, Matrix.cons_val]
  grind [sin_sq_add_cos_sq l, sin_sq_add_cos_sq θ]

/-- **The longitude and latitude computed from a vector belong to its direction.** At the poles the longitude is zero
here; in the program it depends on the compiler. -/
theorem position_lonOf_latOf {y : Space} (hy : y ≠ 0) : position (lonOf y) (latOf y) = ‖y‖⁻¹ • y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hs := norm_sq_space y
  set z : ℂ := ⟨y 0, y 1⟩ with hz
  have hz2 : ‖z‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hc : cos (lonOf y) = cos z.arg := by
    dsimp only [lonOf]; split
    · rw [add_comm, cos_add_two_pi]
    · rfl
  have hsin : sin (lonOf y) = sin z.arg := by
    dsimp only [lonOf]; split
    · rw [add_comm, sin_add_two_pi]
    · rfl
  have h2 : (y 2 / ‖y‖) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), hs]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hlat : sin (latOf y) = y 2 / ‖y‖ := sin_arcsin (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).1
    (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).2
  have hcos : cos (latOf y) = ‖z‖ / ‖y‖ := by
    rw [latOf, cos_arcsin, sqrt_eq_iff_mul_self_eq (by linarith) (by positivity)]
    field_simp
    linarith
  have h0 : ‖z‖ * cos z.arg = y 0 := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = y 1 := Complex.norm_mul_sin_arg z
  ext i
  fin_cases i
  · change cos (latOf y) * cos (lonOf y) = ‖y‖⁻¹ * y 0
    rw [hc, hcos, ← h0]; ring
  · change cos (latOf y) * sin (lonOf y) = ‖y‖⁻¹ * y 1
    rw [hsin, hcos, ← h1]; ring
  · change sin (latOf y) = ‖y‖⁻¹ * y 2
    rw [hlat]; ring

theorem inner_position (lA θA lD θD : ℝ) :
    ⟪position lD θD, position lA θA⟫_ℝ = sin θA * sin θD + cos θA * cos θD * cos (lA - lD) := by
  rw [inner_space, cos_sub]
  simp only [position, PiLp.toLp_apply, Matrix.cons_val]
  ring

/-- The two numbers describe a rotation, unless the points are opposite. -/
theorem turn_sq {lA θA lD θD : ℝ} (h : 1 + ⟪position lD θD, position lA θA⟫_ℝ ≠ 0) :
    turnCos lA θA lD θD ^ 2 + turnSin lA θA lD θD ^ 2 = 1 := by
  rw [inner_position] at h
  rw [turnCos, turnSin, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h)]
  grind [sin_sq_add_cos_sq (lA - lD), sin_sq_add_cos_sq θA, sin_sq_add_cos_sq θD]

/-- **The program turns the wind by the shortest rotation that takes the departure point to the arrival point.** The
right-hand side is the usual formula for this rotation, applied to a vector that is tangent at the departure point. That
the formula describes the shortest rotation is not proved here. -/
theorem windVector_turn {lA θA lD θD : ℝ} (h : 1 + ⟪position lD θD, position lA θA⟫_ℝ ≠ 0) (u v : ℝ) :
    windVector lA θA (turnCos lA θA lD θD * u + turnSin lA θA lD θD * v)
        (-turnSin lA θA lD θD * u + turnCos lA θA lD θD * v)
      = windVector lD θD u v - (⟪windVector lD θD u v, position lA θA⟫_ℝ / (1 + ⟪position lD θD, position lA θA⟫_ℝ))
          • (position lD θD + position lA θA) := by
  rw [inner_position] at h ⊢
  rw [inner_space, turnCos, turnSin]
  have a := sin_sq_add_cos_sq lA
  have b := sin_sq_add_cos_sq lD
  have c := sin_sq_add_cos_sq θA
  have d := sin_sq_add_cos_sq θD
  rw [cos_sub] at h ⊢
  rw [sin_sub]
  ext i
  fin_cases i <;> simp [windVector, position] <;> field_simp <;> grind

end Bjerknes.Advection

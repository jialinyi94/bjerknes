module

public import Bjerknes.Advection.SphereWind
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The departure point

An air parcel that arrives at a grid point after a time step started somewhere else. OpenIFS finds this departure point
by iteration (`LARMES_XYZ` in `arpifs/adiab/`, CY48R1.1; *IFS Documentation – Cy48r1, Part III*, 3.2.2 to 3.2.4). Each
iteration takes the wind at the last estimate, moves back from the arrival point by half a time step with this wind and
half a time step with the wind at the arrival point, and then moves the result radially onto the sphere. The vertical
coordinate is treated in the same way and kept between the highest and the lowest level. By default the program starts
from the departure point of the previous time step and iterates twice (`NITMP = 3`). In the first time step, and in the
vertical also if the vertical wind has changed direction, it starts from a full step back with the wind at the arrival
point.

The wind at the departure point is extrapolated in time, except in the first time step. In the uppermost levels, where
the standard pressure at the lower boundary of the layer is at most 60 hPa, the vertical wind is a mixture of the
extrapolated and the present wind (`LAVENT`).

The radius of the Earth is one here, and the wind at the departure point is any function of the position with a bounded
gradient. The program interpolates it linearly. At the poles themselves the interpolated wind depends a little on the
meridian, so the bound does not hold there in the strict sense.

* `verticalWind_mem`: the mixture lies between the present and the extrapolated wind.
* `switch_small`: **where the product of the two vertical winds is at most 1e-15 in absolute value, the mixture hardly
  depends on its sign**, so that the switch does not react to a change of direction there.
* `departure_unique`: if half the time step times the gradient of the wind is small enough, **there is exactly one
  departure point**, and each iteration reduces the error at least by the factor `rate`.
* `startPoint_mem`: this includes the starting point of the program.
* `projection_small`: if the wind is tangent to the sphere at the departure point, the radial shift there is at most
  three times the square of the distance that the wind covers in a time step. An interpolated wind has a small radial
  part, which adds to this.
* `departure_rotation`: for air that rotates like a solid body, with the exact wind, **the scheme gives an exact
  rotation, without any radial shift**. The angle is `2 * arctan (x / 2)` instead of `x`, which is too small by at most
  `x ^ 3 / 12` (`rotation_error`).
-/

@[expose] public section

namespace Bjerknes.Advection

open Real InnerProductSpace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `LAVENT`: the vertical wind as a rate of change of the coordinate, from the mass flux `m` through the level and the
thickness of the layer in the coordinate and in pressure. -/
def etaVelocity {K : Type*} [Field K] (m dη dp : K) : K := m * dη / dp

/-- `LAVENT`: how much of the extrapolation is kept, for the present vertical wind `w` and the previous one `w'`, with
the default constants `RSCALE` and `RSCALEOFF`. -/
noncomputable def switch (w w' : ℝ) : ℝ := 1 / 2 * (1 - tanh (-1e14 * (w * w' + 1e-14)))

/-- `LAVENT`: the wind that is interpolated to the departure point, for the present wind `V` and the previous one `V'`.
In the first time step it is `V` itself. -/
def extrapolate (V V' : E) : E := (2 : ℝ) • V - V'

/-- `LAVENT`: the vertical wind that is interpolated to the departure point, in the uppermost levels. Below them it is
`extrapolate w w'`. -/
noncomputable def verticalWind (w w' : ℝ) : ℝ := w + switch w w' * (w - w')

/-- `LARMES_XYZ`: one iteration. Half the time step is `h`. The arrival point is `R` on the unit sphere at the vertical
coordinate `η`, with wind `V` and `w`. The functions `Vd` and `wd` give the extrapolated wind at a point, and `lo` and
`hi` are the coordinates of the highest and the lowest level. -/
noncomputable def departureStep (h lo hi : ℝ) (R V : E) (η w : ℝ) (Vd : E × ℝ → E) (wd : E × ℝ → ℝ) (D : E × ℝ) :
    E × ℝ :=
  let y := R - h • (Vd D + V)
  (‖y‖⁻¹ • y, min hi (max lo (η - h * (wd D + w))))

/-- `LARMES_XYZ`: a full time step back with the wind at the arrival point. -/
noncomputable def eulerPoint (h lo hi : ℝ) (R V : E) (η w : ℝ) : E × ℝ :=
  let y := R - (2 * h) • V
  (‖y‖⁻¹ • y, min hi (max lo (η - 2 * h * w)))

/-- `LARMES_XYZ`: the starting point of the iteration, from the departure point `saved` of the previous time step, if
there is one. The previous vertical wind at the arrival point is `w'`. -/
noncomputable def startPoint (h lo hi : ℝ) (R V : E) (η w w' : ℝ) : Option (E × ℝ) → E × ℝ
  | none => eulerPoint h lo hi R V η w
  | some P => (P.1, if 0 < w' * w then P.2 else (eulerPoint h lo hi R V η w).2)

/-- The points of the unit sphere with vertical coordinates from `lo` to `hi`. -/
def shell (E : Type*) [NormedAddCommGroup E] (lo hi : ℝ) : Set (E × ℝ) := Metric.sphere 0 1 ×ˢ Icc lo hi

/-- The factor by which an iteration reduces the error, for wind speeds up to `U` and a gradient up to `L`. -/
noncomputable def rate (h U L : ℝ) : ℝ := h * L / (1 - h * U)

theorem switch_eq_sigmoid (w w' : ℝ) : switch w w' = sigmoid (2 * (1e14 * (w * w' + 1e-14))) := by
  rw [switch, tanh_eq, sigmoid_def]
  set a := 1e14 * (w * w' + 1e-14)
  have e : exp (-(2 * a)) = exp (-a) * exp (-a) := by rw [← exp_add]; ring_nf
  have m : exp a * exp (-a) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have p := exp_pos a
  have q := exp_pos (-a)
  rw [show (-1e14 : ℝ) * (w * w' + 1e-14) = -a by simp only [a]; ring, neg_neg, e]
  field_simp
  linear_combination (2 * exp (-a)) * m

theorem switch_eq (w w' : ℝ) : switch w w' = 1 / (1 + exp (-2 * (1e14 * (w * w' + 1e-14)))) := by
  rw [switch_eq_sigmoid, sigmoid_def, one_div, neg_mul]

theorem switch_mem (w w' : ℝ) : switch w w' ∈ Ioo 0 1 := by
  rw [switch_eq_sigmoid]
  exact ⟨sigmoid_pos _, sigmoid_lt_one _⟩

/-- **The vertical wind lies between the present and the extrapolated one.** -/
theorem verticalWind_mem (w w' : ℝ) : verticalWind w w' ∈ segment ℝ w (2 * w - w') := by
  have h := switch_mem w w'
  refine ⟨1 - switch w w', switch w w', by linarith [h.2], h.1.le, by ring, ?_⟩
  simp only [verticalWind, smul_eq_mul]
  ring

/-- **For slow vertical winds the switch stays close to 0.88, whether the direction changes or not.** -/
theorem switch_small {w w' : ℝ} (h : |w * w'| ≤ 1e-15) : switch w w' ∈ Icc 0.85 0.91 := by
  have ⟨h1, h2⟩ := abs_le.1 h
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have lower : exp (-2.2) ≤ exp (-2 * (1e14 * (w * w' + 1e-14))) := exp_le_exp.2 (by norm_num at h2 ⊢; linarith)
  have upper : exp (-2 * (1e14 * (w * w' + 1e-14))) ≤ exp (-1.8) := exp_le_exp.2 (by norm_num at h1 ⊢; linarith)
  have a : 0.1 ≤ exp (-2.2) := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    have : exp 2.2 ^ 5 = exp 1 ^ 11 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (n := 5) (by norm_num)).1 ?_
    rw [this]
    exact (pow_le_pow_left₀ (exp_pos _).le e2.le 11).trans (by norm_num)
  have b : exp (-1.8) ≤ 0.17 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have : exp 1.8 ^ 5 = exp 1 ^ 9 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    refine (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (n := 5) (by norm_num)).1 ?_
    rw [this]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1.le 9)
  have lo := a.trans lower
  have hi := upper.trans b
  rw [switch_eq]
  generalize exp (-2 * (1e14 * (w * w' + 1e-14))) = e at lo hi
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- Moving two points onto the unit sphere brings them closer, if they are outside of it. Inside, the distance grows at
most by the inverse of their distance `m` from the centre. -/
theorem norm_radial_sub_le {y z : E} {m : ℝ} (hm : 0 < m) (hy : m ≤ ‖y‖) (hz : m ≤ ‖z‖) :
    ‖‖y‖⁻¹ • y - ‖z‖⁻¹ • z‖ ≤ ‖y - z‖ / m := by
  have y0 := hm.trans_le hy
  have z0 := hm.trans_le hz
  rw [le_div_iff₀ hm]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  have e : ‖‖y‖⁻¹ • y - ‖z‖⁻¹ • z‖ ^ 2 * (‖y‖ * ‖z‖) = ‖y - z‖ ^ 2 - (‖y‖ - ‖z‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_norm,
      inv_mul_cancel₀ y0.ne', inv_mul_cancel₀ z0.ne', real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have b : m ^ 2 ≤ ‖y‖ * ‖z‖ := by rw [sq]; exact mul_le_mul hy hz hm.le y0.le
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg ‖‖y‖⁻¹ • y - ‖z‖⁻¹ • z‖), sq_nonneg (‖y‖ - ‖z‖)]

section Iteration

variable {h lo hi U L η w : ℝ} {R V : E} {Vd : E × ℝ → E} {wd : E × ℝ → ℝ}

/-- The point before the radial shift is not near the centre of the Earth, because the wind at the arrival point is
tangent. -/
theorem one_sub_le_norm (hh : 0 ≤ h) (hR : ‖R‖ = 1) (hV : ⟪R, V⟫_ℝ = 0) {v : E} (hv : ‖v‖ ≤ U) :
    1 - h * U ≤ ‖R - h • (v + V)‖ := by
  have a : 1 ≤ ‖R - h • V‖ := by
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, real_inner_smul_right, hV, hR]
    nlinarith [sq_nonneg ‖h • V‖]
  have b : ‖h • v‖ ≤ h * U := by rw [norm_smul, norm_eq_abs, abs_of_nonneg hh]; gcongr
  have c := norm_sub_norm_le (R - h • V) (h • v)
  rw [show R - h • (v + V) = R - h • V - h • v by rw [smul_add]; abel]
  linarith

theorem departureStep_mem (hh : 0 ≤ h) (hU : h * U < 1) (hR : ‖R‖ = 1) (hV : ⟪R, V⟫_ℝ = 0) (hl : lo ≤ hi)
    {D : E × ℝ} (hv : ‖Vd D‖ ≤ U) : departureStep h lo hi R V η w Vd wd D ∈ shell E lo hi := by
  have n := one_sub_le_norm hh hR hV hv
  refine ⟨?_, le_min hl (le_max_left _ _), min_le_left _ _⟩
  rw [mem_sphere_zero_iff_norm, departureStep, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
  linarith

/-- **An iteration brings any two estimates closer by the factor `rate`.** The distance is the larger one of the
horizontal and the vertical distance. -/
theorem departureStep_dist (hh : 0 ≤ h) (hU : h * U < 1) (hU0 : 0 ≤ U) (hL : 0 ≤ L) (hR : ‖R‖ = 1)
    (hV : ⟪R, V⟫_ℝ = 0) {D D' : E × ℝ} (hv : ‖Vd D‖ ≤ U) (hv' : ‖Vd D'‖ ≤ U)
    (hVd : ‖Vd D - Vd D'‖ ≤ L * dist D D') (hwd : |wd D - wd D'| ≤ L * dist D D') :
    dist (departureStep h lo hi R V η w Vd wd D) (departureStep h lo hi R V η w Vd wd D')
      ≤ rate h U L * dist D D' := by
  have m : 0 < 1 - h * U := by linarith
  have d := dist_nonneg (x := D) (y := D')
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_eq_norm]
    refine (norm_radial_sub_le m (one_sub_le_norm hh hR hV hv) (one_sub_le_norm hh hR hV hv')).trans ?_
    rw [show R - h • (Vd D + V) - (R - h • (Vd D' + V)) = -(h • (Vd D - Vd D')) by module, norm_neg, norm_smul,
      norm_eq_abs, abs_of_nonneg hh, rate, div_mul_eq_mul_div, mul_assoc]
    gcongr
  · rw [dist_eq]
    have a := abs_min_sub_min_le_max hi (max lo (η - h * (wd D + w))) hi (max lo (η - h * (wd D' + w)))
    have b := abs_max_sub_max_le_max lo (η - h * (wd D + w)) lo (η - h * (wd D' + w))
    rw [sub_self, abs_zero, max_eq_right (a := (0 : ℝ)) (abs_nonneg _)] at a b
    refine (a.trans b).trans ?_
    rw [show η - h * (wd D + w) - (η - h * (wd D' + w)) = -(h * (wd D - wd D')) by ring, abs_neg, abs_mul,
      abs_of_nonneg hh]
    calc h * |wd D - wd D'| ≤ h * (L * dist D D') := by gcongr
      _ = h * L * dist D D' := by ring
      _ ≤ rate h U L * dist D D' := by
        gcongr
        rw [rate, le_div_iff₀ m]
        nlinarith [mul_nonneg hh hL, mul_nonneg hh hU0]

/-- **There is exactly one departure point, and the iteration finds it from every starting point.** After `n` iterations
the error is at most `rate ^ n` times the first error. The bounds `U` and `L` are for the extrapolated wind, and `L`
also bounds its change with height: where layers are thin and the wind changes quickly with height the condition can
fail. The unit of the vertical coordinate is free, and with it the relative size of the two parts of `L`. -/
theorem departure_unique [CompleteSpace E] (hh : 0 ≤ h) (hU : h * U < 1) (hU0 : 0 ≤ U) (hL : 0 ≤ L)
    (hk : rate h U L < 1) (hR : ‖R‖ = 1) (hV : ⟪R, V⟫_ℝ = 0) (hl : lo ≤ hi)
    (hv : ∀ D ∈ shell E lo hi, ‖Vd D‖ ≤ U)
    (hVd : ∀ D ∈ shell E lo hi, ∀ D' ∈ shell E lo hi, ‖Vd D - Vd D'‖ ≤ L * dist D D')
    (hwd : ∀ D ∈ shell E lo hi, ∀ D' ∈ shell E lo hi, |wd D - wd D'| ≤ L * dist D D') :
    ∃ P ∈ shell E lo hi, departureStep h lo hi R V η w Vd wd P = P
      ∧ (∀ Q ∈ shell E lo hi, departureStep h lo hi R V η w Vd wd Q = Q → Q = P)
      ∧ ∀ D ∈ shell E lo hi, ∀ n : ℕ,
        dist ((departureStep h lo hi R V η w Vd wd)^[n] D) P ≤ rate h U L ^ n * dist D P := by
  set f := departureStep h lo hi R V η w Vd wd with hf
  have k0 : 0 ≤ rate h U L := div_nonneg (mul_nonneg hh hL) (by linarith)
  have maps : MapsTo f (shell E lo hi) (shell E lo hi) := fun D hD => departureStep_mem hh hU hR hV hl (hv D hD)
  have contr : ∀ D ∈ shell E lo hi, ∀ D' ∈ shell E lo hi, dist (f D) (f D') ≤ rate h U L * dist D D' :=
    fun D hD D' hD' => departureStep_dist hh hU hU0 hL hR hV (hv D hD) (hv D' hD') (hVd D hD D' hD') (hwd D hD D' hD')
  have closed : IsClosed (shell E lo hi) := Metric.isClosed_sphere.prod isClosed_Icc
  have start : ((R, lo) : E × ℝ) ∈ shell E lo hi := ⟨by simpa using hR, le_rfl, hl⟩
  have cw : ContractingWith (rate h U L).toNNReal (maps.restrict f _ _) :=
    ⟨toNNReal_lt_one.2 hk, LipschitzWith.of_dist_le_mul fun D D' => by
      rw [coe_toNNReal _ k0]; exact contr D D.2 D' D'.2⟩
  obtain ⟨P, hP, fixed, -⟩ := cw.exists_fixedPoint' closed.isComplete maps start (edist_ne_top _ _)
  have hp : Function.IsFixedPt (maps.restrict f _ _) ⟨P, hP⟩ := Subtype.ext fixed
  refine ⟨P, hP, fixed, fun Q hQ hq => congrArg Subtype.val
    (cw.fixedPoint_unique' (x := ⟨Q, hQ⟩) (Subtype.ext hq) hp), fun D hD n => ?_⟩
  have a := (cw.toLipschitzWith.iterate n).dist_le_mul ⟨D, hD⟩ ⟨P, hP⟩
  rw [(hp.iterate n).eq, Subtype.dist_eq, maps.iterate_restrict] at a
  rwa [NNReal.coe_pow, coe_toNNReal _ k0] at a

/-- The starting point lies in the same set, so the iteration converges from it. -/
theorem startPoint_mem (hR : ‖R‖ = 1) (hV : ⟪R, V⟫_ℝ = 0) (hl : lo ≤ hi) (w' : ℝ) {saved : Option (E × ℝ)}
    (hs : ∀ P ∈ saved, P ∈ shell E lo hi) : startPoint h lo hi R V η w w' saved ∈ shell E lo hi := by
  have euler : eulerPoint h lo hi R V η w ∈ shell E lo hi := by
    have n : ‖R - (2 * h) • V‖ ≠ 0 := by
      intro e
      have := norm_sub_sq_real R ((2 * h) • V)
      rw [e, hR, real_inner_smul_right, hV] at this
      nlinarith [sq_nonneg ‖(2 * h) • V‖]
    refine ⟨?_, le_min hl (le_max_left _ _), min_le_left _ _⟩
    simp [eulerPoint, norm_smul, n]
  cases saved with
  | none => exact euler
  | some P =>
    have := hs P rfl
    refine ⟨this.1, ?_⟩
    simp only [startPoint]
    split
    exacts [this.2, euler.2]

/-- **The radial shift is small** at the departure point. With `2 * h` the time step, `2 * h * U` is the distance that
the wind covers in it. The wind `v` at the departure point has a radial part of at most `ε`, because it is interpolated
between winds that are tangent to the sphere at other points. -/
theorem projection_small (hh : 0 ≤ h) (hU : h * U < 1) (hR : ‖R‖ = 1) (hV : ⟪R, V⟫_ℝ = 0) (hVU : ‖V‖ ≤ U) {v D : E}
    (hv : ‖v‖ ≤ U) {ε : ℝ} (ht : |⟪D, v⟫_ℝ| ≤ ε) (hD : D = ‖R - h • (v + V)‖⁻¹ • (R - h • (v + V))) :
    |‖R - h • (v + V)‖ - 1| ≤ 3 * (2 * h * U) ^ 2 + 2 * h * ε := by
  set y := R - h • (v + V) with hy
  have n0 : 0 < ‖y‖ := lt_of_lt_of_le (by linarith) (one_sub_le_norm hh hR hV hv)
  have U0 := (norm_nonneg V).trans hVU
  have s : ‖h • (v + V)‖ ≤ 2 * h * U := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg hh]
    nlinarith [norm_add_le v V, mul_le_mul_of_nonneg_left ((norm_add_le v V).trans (add_le_add hv hVU)) hh]
  have yR : ‖R - y‖ ≤ 2 * h * U := by rw [hy, sub_sub_cancel]; exact s
  have yD : ‖y - D‖ = |‖y‖ - 1| := by
    rw [hD, show y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y by module, norm_smul, norm_eq_abs, ← abs_norm y, ← abs_mul, abs_norm]
    congr 1
    field_simp
  have yD' : |‖y‖ - 1| ≤ 2 * h * U := by
    have := abs_norm_sub_norm_le y R
    rw [hR, norm_sub_rev y R] at this
    exact this.trans yR
  have RD : ‖R - D‖ ≤ 4 * h * U := by
    have := norm_sub_le_norm_sub_add_norm_sub R y D
    linarith
  have ip : |⟪R, v⟫_ℝ| ≤ 4 * h * U * U + ε := by
    rw [show ⟪R, v⟫_ℝ = ⟪R - D, v⟫_ℝ + ⟪D, v⟫_ℝ by rw [inner_sub_left, sub_add_cancel]]
    exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul RD hv (norm_nonneg _) (by positivity))) ht)
  have sq1 : ‖y‖ ^ 2 - 1 = ‖h • (v + V)‖ ^ 2 - 2 * h * ⟪R, v⟫_ℝ := by
    rw [hy, norm_sub_sq_real, hR, real_inner_smul_right, inner_add_right, hV]
    ring
  have sq2 : |‖y‖ ^ 2 - 1| ≤ 3 * (2 * h * U) ^ 2 + 2 * h * ε := by
    have ⟨i1, i2⟩ := abs_le.1 ip
    have t : ‖h • (v + V)‖ ^ 2 ≤ (2 * h * U) ^ 2 := by gcongr
    have j1 := mul_le_mul_of_nonneg_left i1 (mul_nonneg two_pos.le hh)
    have j2 := mul_le_mul_of_nonneg_left i2 (mul_nonneg two_pos.le hh)
    rw [sq1, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖h • (v + V)‖, sq_nonneg (h * U)]
  refine le_trans ?_ sq2
  rw [show ‖y‖ ^ 2 - 1 = (‖y‖ - 1) * (‖y‖ + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < ‖y‖ + 1)]
  nlinarith [abs_nonneg (‖y‖ - 1)]

end Iteration

/-- The wind of air that rotates about the axis of the Earth with angular velocity `Ω`, as a function of the
position. -/
def rotationWind (Ω : ℝ) (x : Space) : Space := !₂[-Ω * x 1, Ω * x 0, 0]

theorem rotationWind_position (Ω l θ : ℝ) : rotationWind Ω (position l θ) = windVector l θ (Ω * cos θ) 0 := by
  ext i
  fin_cases i <;> simp [rotationWind, position, windVector] <;> ring

/-- **For air that rotates like a solid body the departure point is an exact rotation of the arrival point**, and the
point needs no radial shift. Any axis can be the axis of the Earth here, because the iteration uses only vectors. -/
theorem departure_rotation (h Ω l θ : ℝ) :
    let D := position (l - 2 * arctan (h * Ω)) θ
    position l θ - h • (rotationWind Ω D + rotationWind Ω (position l θ)) = D := by
  intro D
  set a := arctan (h * Ω) with ha
  have c : cos a ≠ 0 := (cos_arctan_pos _).ne'
  have t : sin a = h * Ω * cos a := by rw [← tan_mul_cos c, ha, tan_arctan]
  have e := sin_sq_add_cos_sq a
  have C : cos (l - 2 * a) = cos l * (2 * cos a ^ 2 - 1) + sin l * (2 * sin a * cos a) := by
    rw [cos_sub, cos_two_mul, sin_two_mul]
  have S : sin (l - 2 * a) = sin l * (2 * cos a ^ 2 - 1) - cos l * (2 * sin a * cos a) := by
    rw [sin_sub, cos_two_mul, sin_two_mul]
  ext i
  fin_cases i <;> simp [D, rotationWind, position] <;> grind

/-- The angle is too small, by at most a twelfth of its third power. -/
theorem rotation_error {x : ℝ} (hx : 0 ≤ x) : x - 2 * arctan (x / 2) ∈ Icc 0 (x ^ 3 / 12) := by
  have mono : Monotone fun y : ℝ => y ^ 3 / 3 - y + arctan y := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun y => y ^ 4 / (1 + y ^ 2)) (fun y => ?_) fun y => by positivity
    have d := (((hasDerivAt_pow 3 y).div_const 3).sub (hasDerivAt_id y)).add (hasDerivAt_arctan y)
    refine HasDerivAt.congr_deriv d ?_
    push_cast
    field_simp
    ring
  have m := mono (show 0 ≤ x / 2 by positivity)
  simp only [arctan_zero] at m
  have e : (x / 2) ^ 3 / 3 = x ^ 3 / 24 := by ring
  exact ⟨by linarith [arctan_le_self (show 0 ≤ x / 2 by positivity)], by linarith⟩

end Bjerknes.Advection

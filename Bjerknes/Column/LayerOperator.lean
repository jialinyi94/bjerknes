module

public import Bjerknes.Column.SplineFit
public import Bjerknes.Column.SplineOperator
public import Bjerknes.Column.VerticalOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The integral operator of OpenIFS for any number of layers

With `n + 2` layers, whose full levels are `x 0 < ... < x (n + 1)`, the default construction uses
(`SUVFE_KNOT`, `SUVFE_OPER_SETUP`, `SUNH_VERTFESPLINE` in `arpifs/setup/`, CY48R1.1):

* data: slope at the top, values at the full levels, slope at the surface;
* input splines: cubic, with knots at the full levels except the first and the last;
* output splines: cubic, zero at the top, with knots halfway between neighbouring full levels;
* output points: the full levels and the surface.

The B-splines of the program are replaced by powers and truncated powers. The results hold for every
basis of the same spaces. That the B-splines are such a basis is standard, and is not proved here. The
knots are written at their final places, not by the formula of the program.

* `isUnit_fitMatrix_of_span_eq`, `isUnit_massMatrix_of_span_eq`: both inverted matrices are invertible.
* `operatorMatrix_eq_layerOperator`: every basis of these spaces gives the same operator.
* `layerOperator_spec`: so the matrix fits, integrates, projects and evaluates.
* `layerOperator_const`: it is exact for constant data.
* `isLevels_etaFull`: the default levels meet the only assumption, that levels increase.
* `layerIntegral_exact_iff`: with zero slope at both ends, as the program prescribes, it is exact on the
  whole column only for a constant fit.
* `layerMatrix`: the same operator as a matrix on layer values, for the theorems of `VerticalOperator`.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset Matrix Set intervalIntegral

/-- `(s - τ)³` below the knot `τ`, and zero above it (`s` increases downwards). -/
noncomputable def truncatedCube (τ s : ℝ) : ℝ := max (s - τ) 0 ^ 3

theorem truncatedCube_of_le {τ s : ℝ} (h : s ≤ τ) : truncatedCube τ s = 0 := by
  rw [truncatedCube, max_eq_right (by linarith), zero_pow three_ne_zero]

theorem truncatedCube_of_ge {τ s : ℝ} (h : τ ≤ s) : truncatedCube τ s = (s - τ) ^ 3 := by
  rw [truncatedCube, max_eq_left (by linarith)]

private theorem hasDerivAt_max_pow (τ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max (y - τ) 0 ^ (n + 2)) ((n + 2) * max (x - τ) 0 ^ (n + 1)) x := by
  have hp (y : ℝ) : HasDerivAt (fun y : ℝ => (y - τ) ^ (n + 2)) ((n + 2) * (y - τ) ^ (n + 1)) y := by
    refine (((hasDerivAt_id y).sub_const τ).pow (n + 2)).congr_deriv ?_
    push_cast
    simp
  rcases lt_trichotomy x τ with h | rfl | h
  · rw [max_eq_right (by linarith), zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (by linarith [mem_Iio.1 hy]), zero_pow (by omega)]
  · rw [sub_self, max_self, zero_pow (by omega), mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := x)]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun y hy => ?_) (by simp)
      rw [max_eq_right (by linarith [mem_Iic.1 hy]), zero_pow (by omega)]
    · refine ((hp x).hasDerivWithinAt.congr (fun y hy => ?_) (by simp)).congr_deriv (by simp)
      rw [max_eq_left (by linarith [mem_Ici.1 hy])]
  · rw [max_eq_left (by linarith)]
    refine (hp x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (by linarith [mem_Ioi.1 hy])]

/-- A truncated cube is twice continuously differentiable. -/
theorem contDiff_truncatedCube (τ : ℝ) : ContDiff ℝ 2 (truncatedCube τ) := by
  have d1 : deriv (fun y : ℝ => max (y - τ) 0 ^ 3) = fun y => 3 * max (y - τ) 0 ^ 2 := by
    funext y
    exact (hasDerivAt_max_pow τ 1 y).deriv.trans (by norm_num)
  have d2 : deriv (fun y : ℝ => max (y - τ) 0 ^ 2) = fun y => 2 * max (y - τ) 0 := by
    funext y
    exact (hasDerivAt_max_pow τ 0 y).deriv.trans (by norm_num)
  change ContDiff ℝ 2 fun y : ℝ => max (y - τ) 0 ^ 3
  refine (contDiff_succ_iff_deriv (n := 1)).2
    ⟨fun y => (hasDerivAt_max_pow τ 1 y).differentiableAt, by simp, ?_⟩
  rw [d1]
  refine contDiff_const.mul (contDiff_one_iff_deriv.2
    ⟨fun y => (hasDerivAt_max_pow τ 0 y).differentiableAt, ?_⟩)
  rw [d2]
  fun_prop

variable {n : ℕ} {x : ℕ → ℝ}

/-- Input splines: `1, s, s², s³` and a truncated cube for each of the knots `x 1, ..., x n`. -/
noncomputable def inputBasis (n : ℕ) (x : ℕ → ℝ) (i : Fin (n + 4)) : ℝ → ℝ :=
  if (i : ℕ) < 4 then fun s => s ^ (i : ℕ) else truncatedCube (x (i - 3))

/-- Knots of the output splines, `n + 1` in number. -/
noncomputable def outputKnot (x : ℕ → ℝ) (j : ℕ) : ℝ := (x j + x (j + 1)) / 2

/-- Output splines: `s, s², s³` and a truncated cube for each knot. All vanish at the top. -/
noncomputable def outputBasis (n : ℕ) (x : ℕ → ℝ) (i : Fin (n + 4)) : ℝ → ℝ :=
  if (i : ℕ) < 3 then fun s => s ^ ((i : ℕ) + 1) else truncatedCube (outputKnot x (i - 3))

/-- Data of a profile: slope at the top, values at the full levels, slope at the surface. -/
noncomputable def layerData (n : ℕ) (x : ℕ → ℝ) (i : Fin (n + 4)) (f : ℝ → ℝ) : ℝ :=
  if (i : ℕ) = 0 then deriv f 0 else if (i : ℕ) = n + 3 then deriv f 1 else f (x (i - 1))

/-- Output points: the full levels, then the surface. -/
noncomputable def outputPoint (n : ℕ) (x : ℕ → ℝ) (k : Fin (n + 3)) : ℝ :=
  if (k : ℕ) = n + 2 then 1 else x k

/-- The operator `RINTBF11` for `n + 2` layers with full levels `x`. Columns are data, rows are output
points. -/
noncomputable def layerOperator (n : ℕ) (x : ℕ → ℝ) : Matrix (Fin (n + 3)) (Fin (n + 4)) ℝ :=
  operatorMatrix (layerData n x) (inputBasis n x) (outputBasis n x) (outputPoint n x)

/-- The full levels increase and lie inside the column. -/
structure IsLevels (n : ℕ) (x : ℕ → ℝ) : Prop where
  pos : 0 < x 0
  lt_one : x (n + 1) < 1
  lt_succ : ∀ i ≤ n, x i < x (i + 1)

theorem contDiff_inputBasis (i : Fin (n + 4)) : ContDiff ℝ 2 (inputBasis n x i) := by
  unfold inputBasis
  split_ifs
  · fun_prop
  · exact contDiff_truncatedCube _

theorem contDiff_outputBasis (i : Fin (n + 4)) : ContDiff ℝ 2 (outputBasis n x i) := by
  unfold outputBasis
  split_ifs
  · fun_prop
  · exact contDiff_truncatedCube _

theorem contDiff_combination {φ : Fin (n + 4) → ℝ → ℝ} (h : ∀ i, ContDiff ℝ 2 (φ i))
    (c : Fin (n + 4) → ℝ) : ContDiff ℝ 2 (combination φ c) := by
  unfold combination
  fun_prop

/-- The data are linear in the profile. -/
theorem layerData_combination (i : Fin (n + 4)) (c : Fin (n + 4) → ℝ) :
    layerData n x i (combination (inputBasis n x) c)
      = ∑ j, c j * layerData n x i (inputBasis n x j) := by
  have h (s : ℝ) : deriv (combination (inputBasis n x) c) s
      = ∑ j, c j * deriv (inputBasis n x j) s := by
    have d (j : Fin (n + 4)) : DifferentiableAt ℝ (inputBasis n x j) s :=
      ((contDiff_inputBasis j).differentiable two_ne_zero) s
    exact (HasDerivAt.fun_sum fun j _ => (d j).hasDerivAt.const_mul (c j)).deriv
  unfold layerData
  split_ifs
  · exact h 0
  · exact h 1
  · rfl

/-- Cubics and truncated cubes with distinct knots inside the column are linearly independent there. -/
theorem coefficients_eq_zero {m : ℕ} {τ b : ℕ → ℝ} {a₀ a₁ a₂ a₃ : ℝ} (h0 : ∀ j < m, 0 < τ j)
    (h1 : ∀ j < m, τ j < 1) (hτ : ∀ i j, i < j → j < m → τ i < τ j)
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      cub a₀ a₁ a₂ a₃ s + ∑ j ∈ range m, b j * truncatedCube (τ j) s = 0) :
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧ ∀ j < m, b j = 0 := by
  have hcub : a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
    obtain ⟨e, he, he1, hle⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ j < m, e ≤ τ j := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨1, one_pos, le_rfl, fun j hj => by omega⟩
      · refine ⟨τ 0, h0 0 hm, (h1 0 hm).le, fun j hj => ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact le_rfl
        · exact (hτ 0 j hj0 hj).le
    have hp (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ e) : cub a₀ a₁ a₂ a₃ s = 0 := by
      have := h s ⟨hs0, hs.trans he1⟩
      rwa [sum_eq_zero fun j hj => by
        rw [truncatedCube_of_le (hs.trans (hle j (mem_range.1 hj))), mul_zero], add_zero] at this
    have p0 := hp 0 le_rfl he.le
    have p1 := hp (e / 3) (by positivity) (by linarith)
    have p2 := hp (2 * (e / 3)) (by positivity) (by linarith)
    have p3 := hp (3 * (e / 3)) (by positivity) (by linarith)
    have hu : e / 3 ≠ 0 := by positivity
    generalize e / 3 = u at *
    simp only [cub] at p0 p1 p2 p3
    have q0 : a₀ = 0 := by linarith
    have q1 : a₁ * u = 0 := by linear_combination 3 * p1 - 3 / 2 * p2 + 1 / 3 * p3 - 11 / 6 * p0
    have q2 : a₂ * u ^ 2 = 0 := by linear_combination -5 / 2 * p1 + 2 * p2 - 1 / 2 * p3 + p0
    have q3 : a₃ * u ^ 3 = 0 := by linear_combination 1 / 2 * p1 - 1 / 2 * p2 + 1 / 6 * p3 - 1 / 6 * p0
    exact ⟨q0, (mul_eq_zero.1 q1).resolve_right hu,
      (mul_eq_zero.1 q2).resolve_right (pow_ne_zero 2 hu),
      (mul_eq_zero.1 q3).resolve_right (pow_ne_zero 3 hu)⟩
  refine ⟨hcub, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    obtain ⟨e, he, he1, hle⟩ : ∃ e : ℝ, τ j < e ∧ e ≤ 1 ∧ ∀ i < m, j < i → e ≤ τ i := by
      rcases Nat.lt_or_ge (j + 1) m with hm | hm
      · refine ⟨τ (j + 1), hτ j (j + 1) (by omega) hm, (h1 _ hm).le, fun i hi hji => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hji) with rfl | h'
        · exact le_rfl
        · exact (hτ _ _ h' hi).le
      · exact ⟨1, h1 j hj, le_rfl, fun i hi hji => by omega⟩
    have := h e ⟨(h0 j hj).le.trans he.le, he1⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcub
    rw [sum_eq_single j (fun i hi hij => ?_) fun hn => absurd (mem_range.2 hj) hn,
      truncatedCube_of_ge he.le] at this
    · have hb : b j * (e - τ j) ^ 3 = 0 := by simpa [cub] using this
      exact (mul_eq_zero.1 hb).resolve_right (pow_ne_zero 3 (sub_ne_zero.2 he.ne'))
    · rcases Nat.lt_or_ge i j with h' | h'
      · rw [ih i h' (h'.trans hj), zero_mul]
      · rw [truncatedCube_of_le (hle i (mem_range.1 hi) (by omega)), mul_zero]

/-- Coefficients with a natural number as index. -/
private def coeff (c : Fin (n + 4) → ℝ) (k : ℕ) : ℝ := if h : k < n + 4 then c ⟨k, h⟩ else 0

private theorem combination_inputBasis (c : Fin (n + 4) → ℝ) (s : ℝ) :
    combination (inputBasis n x) c s = cub (coeff c 0) (coeff c 1) (coeff c 2) (coeff c 3) s
      + ∑ j ∈ range n, coeff c (j + 4) * truncatedCube (x (j + 1)) s := by
  have : combination (inputBasis n x) c s = ∑ k ∈ range (n + 4),
      coeff c k * (if k < 4 then fun s => s ^ k else truncatedCube (x (k - 3)) : ℝ → ℝ) s := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => coeff c k
      * (if k < 4 then fun s => s ^ k else truncatedCube (x (k - 3)) : ℝ → ℝ) s)]
    exact sum_congr rfl fun i _ => by simp [coeff, inputBasis]
  have e (j : ℕ) : (if j + 1 + 1 + 1 + 1 < 4 then fun s => s ^ (j + 1 + 1 + 1 + 1)
      else truncatedCube (x (j + 1 + 1 + 1 + 1 - 3)) : ℝ → ℝ) = truncatedCube (x (j + 1)) := by
    rw [ite_eq_right (by omega)]
    rfl
  rw [this]
  simp only [sum_range_succ', e]
  simp [cub]
  ring

private theorem combination_outputBasis (c : Fin (n + 4) → ℝ) (s : ℝ) :
    combination (outputBasis n x) c s = cub 0 (coeff c 0) (coeff c 1) (coeff c 2) s
      + ∑ j ∈ range (n + 1), coeff c (j + 3) * truncatedCube (outputKnot x j) s := by
  have : combination (outputBasis n x) c s = ∑ k ∈ range (n + 1 + 3), coeff c k
      * (if k < 3 then fun s => s ^ (k + 1) else truncatedCube (outputKnot x (k - 3)) : ℝ → ℝ) s := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => coeff c k
      * (if k < 3 then fun s => s ^ (k + 1) else truncatedCube (outputKnot x (k - 3)) : ℝ → ℝ) s)]
    exact sum_congr rfl fun i _ => by simp [coeff, outputBasis]
  have e (j : ℕ) : (if j + 1 + 1 + 1 < 3 then fun s => s ^ (j + 1 + 1 + 1 + 1)
      else truncatedCube (outputKnot x (j + 1 + 1 + 1 - 3)) : ℝ → ℝ)
        = truncatedCube (outputKnot x j) := by
    rw [ite_eq_right (by omega)]
    rfl
  rw [this, sum_range_succ', sum_range_succ', sum_range_succ']
  simp only [e]
  simp [cub]
  ring

theorem IsLevels.lt (hx : IsLevels n x) : ∀ i j, i < j → j ≤ n + 1 → x i < x j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro h; exact hx.lt_succ i (by omega)
  | succ j hj ih => intro h; exact (ih (by omega)).trans (hx.lt_succ j (by omega))

theorem IsLevels.pos' (hx : IsLevels n x) {i : ℕ} (hi : i ≤ n + 1) : 0 < x i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact hx.pos
  · exact hx.pos.trans (hx.lt 0 i h hi)

theorem IsLevels.lt_one' (hx : IsLevels n x) {i : ℕ} (hi : i ≤ n + 1) : x i < 1 := by
  rcases Nat.eq_or_lt_of_le hi with rfl | h
  · exact hx.lt_one
  · exact (hx.lt i _ h le_rfl).trans hx.lt_one

private theorem eq_zero_of_coeff {c : Fin (n + 4) → ℝ} (h : ∀ k < n + 4, coeff c k = 0) : c = 0 := by
  funext i
  simpa [coeff] using h i i.2

/-- Only zero coefficients give an output spline that is zero on the column. -/
theorem combination_outputBasis_injective (hx : IsLevels n x) (c : Fin (n + 4) → ℝ)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, combination (outputBasis n x) c s = 0) : c = 0 := by
  simp only [combination_outputBasis] at hc
  have hk (j : ℕ) (hj : j < n + 1) := hx.lt_succ j (by omega)
  obtain ⟨⟨-, a0, a1, a2⟩, hb⟩ := coefficients_eq_zero
    (fun j hj => by
      have := hx.pos' (i := j) (by omega)
      have := hx.pos' (i := j + 1) (by omega)
      unfold outputKnot; linarith)
    (fun j hj => by
      have := hx.lt_one' (i := j) (by omega)
      have := hx.lt_one' (i := j + 1) (by omega)
      unfold outputKnot; linarith)
    (fun i j hij hj => by
      have := hx.lt i j hij (by omega)
      have := hx.lt (i + 1) (j + 1) (by omega) (by omega)
      unfold outputKnot; linarith) hc
  refine eq_zero_of_coeff fun k hk => ?_
  match k with
  | 0 => exact a0
  | 1 => exact a1
  | 2 => exact a2
  | k + 3 => exact hb k (by omega)

/-- **The mass matrix is invertible** for any number of layers. -/
theorem isUnit_massMatrix (hx : IsLevels n x) : IsUnit (massMatrix (outputBasis n x)).det :=
  isUnit_det_massMatrix (fun i => (contDiff_outputBasis i).continuous)
    (combination_outputBasis_injective hx)

theorem IsCubicOn.add {f g : ℝ → ℝ} {u v : ℝ} (hf : IsCubicOn f u v) (hg : IsCubicOn g u v) :
    IsCubicOn (fun s => f s + g s) u v := by
  obtain ⟨a, b, c, d, h⟩ := hf
  obtain ⟨a', b', c', d', h'⟩ := hg
  refine ⟨a + a', b + b', c + c', d + d', fun s hs => ?_⟩
  simp only [h s hs, h' s hs, cub]
  ring

theorem IsCubicOn.const_mul {f : ℝ → ℝ} {u v : ℝ} (r : ℝ) (hf : IsCubicOn f u v) :
    IsCubicOn (fun s => r * f s) u v := by
  obtain ⟨a, b, c, d, h⟩ := hf
  refine ⟨r * a, r * b, r * c, r * d, fun s hs => ?_⟩
  simp only [h s hs, cub]
  ring

/-- A combination of input splines is one cubic where there is no knot. -/
theorem isCubicOn_combination (c : Fin (n + 4) → ℝ) {u v : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ n → x i ∉ Ioo u v) : IsCubicOn (combination (inputBasis n x) c) u v := by
  have hs : ∀ m ≤ n, IsCubicOn
      (fun s => ∑ j ∈ range m, coeff c (j + 4) * truncatedCube (x (j + 1)) s) u v := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, 0, 0, 0, fun s _ => by simp [cub]⟩
    | succ m ih =>
      intro hm
      simp only [sum_range_succ]
      refine (ih (by omega)).add (IsCubicOn.const_mul _ ?_)
      have := h (m + 1) (by omega) hm
      rcases le_or_gt (x (m + 1)) u with hu | hu
      · refine ⟨-x (m + 1) ^ 3, 3 * x (m + 1) ^ 2, -3 * x (m + 1), 1, fun s hs => ?_⟩
        rw [truncatedCube_of_ge (hu.trans hs.1), cub]
        ring
      · refine ⟨0, 0, 0, 0, fun s hs => ?_⟩
        have hv : v ≤ x (m + 1) := not_lt.1 fun hv => this ⟨hu, hv⟩
        rw [truncatedCube_of_le (hs.2.trans hv)]
        simp [cub]
  obtain ⟨a, b, c', d, hh⟩ := IsCubicOn.add
    (f := cub (coeff c 0) (coeff c 1) (coeff c 2) (coeff c 3)) ⟨_, _, _, _, fun _ _ => rfl⟩
    (hs n le_rfl)
  exact ⟨a, b, c', d, fun s hs => (combination_inputBasis c s).trans (hh s hs)⟩

/-- **The fit matrix is invertible** for any number of layers. -/
theorem isUnit_fitMatrix (hx : IsLevels n x) :
    IsUnit (fitMatrix (layerData n x) (inputBasis n x)).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (fitMatrix (layerData n x) (inputBasis n x)).mulVecLin).2
    fun c hc => ?_
  have hd (i : Fin (n + 4)) : layerData n x i (combination (inputBasis n x) c) = 0 := by
    have := congrFun hc i
    rw [layerData_combination]
    simpa [mulVec, dotProduct, fitMatrix, mul_comm] using this
  have hz := spline_eq_zero hx.pos hx.lt_one hx.lt_succ
    (contDiff_combination contDiff_inputBasis c)
    (fun u v _ _ _ h => isCubicOn_combination c h)
    (fun i hi => by
      have := hd ⟨i + 1, by omega⟩
      simpa [layerData, show i ≠ n + 2 by omega] using this)
    (by simpa [layerData] using hd ⟨0, by omega⟩)
    (by simpa [layerData] using hd ⟨n + 3, by omega⟩)
  simp only [combination_inputBasis] at hz
  obtain ⟨⟨a0, a1, a2, a3⟩, hb⟩ := coefficients_eq_zero
    (fun j hj => hx.pos' (i := j + 1) (by omega)) (fun j hj => hx.lt_one' (i := j + 1) (by omega))
    (fun i j hij hj => hx.lt (i + 1) (j + 1) (by omega) (by omega)) hz
  refine eq_zero_of_coeff fun k hk => ?_
  match k with
  | 0 => exact a0
  | 1 => exact a1
  | 2 => exact a2
  | 3 => exact a3
  | k + 4 => exact hb k (by omega)

/-! ### Any other basis of the same spaces -/

theorem linearIndependent_inputBasis (hx : IsLevels n x) :
    LinearIndependent ℝ (inputBasis n x) := by
  refine linearIndependent_of_combination fun c hc => ?_
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_fitMatrix hx)) ?_
  funext i
  have h := layerData_combination (x := x) i c
  have h0 : layerData n x i (fun _ => 0) = 0 := by
    unfold layerData
    split_ifs <;> simp
  rw [hc, show (0 : ℝ → ℝ) = fun _ => 0 from rfl, h0] at h
  simpa [mulVec, dotProduct, fitMatrix, mul_comm] using h.symm

theorem linearIndependent_outputBasis (hx : IsLevels n x) :
    LinearIndependent ℝ (outputBasis n x) :=
  linearIndependent_of_combination fun c hc =>
    combination_outputBasis_injective hx c fun s _ => congrFun hc s

/-- The fit matrix is invertible for every family of functions that spans the input splines. -/
theorem isUnit_fitMatrix_of_span_eq (hx : IsLevels n x) {φ : Fin (n + 4) → ℝ → ℝ}
    (h : Submodule.span ℝ (Set.range (inputBasis n x)) = Submodule.span ℝ (Set.range φ)) :
    IsUnit (fitMatrix (layerData n x) φ).det := by
  obtain ⟨P, hP, rfl⟩ := exists_changeBasis (linearIndependent_inputBasis hx) h
  rw [fitMatrix_changeBasis layerData_combination, det_mul, det_transpose]
  exact (isUnit_fitMatrix hx).mul hP

/-- The mass matrix is invertible for every family of functions that spans the output splines. -/
theorem isUnit_massMatrix_of_span_eq (hx : IsLevels n x) {ψ : Fin (n + 4) → ℝ → ℝ}
    (h : Submodule.span ℝ (Set.range (outputBasis n x)) = Submodule.span ℝ (Set.range ψ)) :
    IsUnit (massMatrix ψ).det := by
  obtain ⟨Q, hQ, rfl⟩ := exists_changeBasis (linearIndependent_outputBasis hx) h
  rw [massMatrix_changeBasis fun i => (contDiff_outputBasis i).continuous, det_mul, det_mul,
    det_transpose]
  exact (hQ.mul (isUnit_massMatrix hx)).mul hQ

/-- **Every basis of the same spaces gives `layerOperator`.** -/
theorem operatorMatrix_eq_layerOperator (hx : IsLevels n x) {φ ψ : Fin (n + 4) → ℝ → ℝ}
    (hφ : Submodule.span ℝ (Set.range (inputBasis n x)) = Submodule.span ℝ (Set.range φ))
    (hψ : Submodule.span ℝ (Set.range (outputBasis n x)) = Submodule.span ℝ (Set.range ψ)) :
    operatorMatrix (layerData n x) φ ψ (outputPoint n x) = layerOperator n x :=
  operatorMatrix_eq_of_span_eq layerData_combination (fun i => (contDiff_inputBasis i).continuous)
    (fun i => (contDiff_outputBasis i).continuous) (linearIndependent_inputBasis hx)
    (linearIndependent_outputBasis hx) hφ hψ

/-- The spline fitted to the data `y`. -/
noncomputable def layerFit (n : ℕ) (x : ℕ → ℝ) (y : Fin (n + 4) → ℝ) : ℝ → ℝ :=
  combination (inputBasis n x) (fitCoefficients (layerData n x) (inputBasis n x) y)

/-- The projected integral of the fitted spline. -/
noncomputable def layerIntegral (n : ℕ) (x : ℕ → ℝ) (y : Fin (n + 4) → ℝ) : ℝ → ℝ :=
  combination (outputBasis n x)
    (projectionCoefficients (layerData n x) (inputBasis n x) (outputBasis n x) y)

/-- **What the operator does**, for any number of layers: `layerFit` has the data `y`, `layerIntegral`
is the projection of its integral from the top, and the matrix returns the values of the latter at the
full levels and at the surface. -/
theorem layerOperator_spec (hx : IsLevels n x) (y : Fin (n + 4) → ℝ) :
    (∀ i, layerData n x i (layerFit n x y) = y i) ∧
      IsProjection (Submodule.span ℝ (Set.range (outputBasis n x))) (layerFit n x y)
        (layerIntegral n x y) ∧
      ∀ k, (layerOperator n x *ᵥ y) k = layerIntegral n x y (outputPoint n x k) :=
  operatorMatrix_mulVec layerData_combination (fun i => (contDiff_inputBasis i).continuous)
    (fun i => (contDiff_outputBasis i).continuous) (isUnit_fitMatrix hx) (isUnit_massMatrix hx) y

/-- The coordinate `η` is an output spline. -/
theorem id_mem_span_outputBasis :
    (fun s => s) ∈ Submodule.span ℝ (Set.range (outputBasis n x)) :=
  Submodule.subset_span ⟨⟨0, by omega⟩, by funext s; simp [outputBasis]⟩

/-- **Constant data are integrated exactly**, for any number of layers. -/
theorem layerOperator_const (hx : IsLevels n x) (a : ℝ) (k : Fin (n + 3)) :
    (layerOperator n x *ᵥ fun i => a * layerData n x i fun _ => 1) k = a * outputPoint n x k := by
  refine operatorMatrix_const layerData_combination (fun i => (contDiff_inputBasis i).continuous)
    (fun i => (contDiff_outputBasis i).continuous) (isUnit_fitMatrix hx) (isUnit_massMatrix hx)
    (c₁ := Pi.single ⟨0, by omega⟩ 1) ?_ id_mem_span_outputBasis a ?_
  · funext s
    simp [combination, Pi.single_apply, inputBasis]
  · unfold outputPoint
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hx.pos' (by omega)).le, (hx.lt_one' (by omega)).le⟩

/-- A truncated cube is a cubic spline with one knot. -/
theorem isCubicSpline_truncatedCube {K : Finset ℝ} {τ : ℝ} (h : τ ∈ K) :
    IsCubicSpline K (truncatedCube τ) where
  contDiff := contDiff_truncatedCube τ
  eventuallyEq y hy := by
    have hne : y ≠ τ := fun e => hy (e ▸ h)
    rcases lt_or_gt_of_ne hne with h' | h'
    · refine ⟨0, by simp, ?_⟩
      filter_upwards [Iio_mem_nhds h'] with z hz
      rw [truncatedCube_of_le (mem_Iio.1 hz).le, Polynomial.eval_zero]
    · refine ⟨(Polynomial.X - Polynomial.C τ) ^ 3, by compute_degree, ?_⟩
      filter_upwards [Ioi_mem_nhds h'] with z hz
      rw [truncatedCube_of_ge (mem_Ioi.1 hz).le]
      simp

/-- Every output spline, and every combination of them, is a cubic spline. -/
theorem isCubicSpline_of_mem_span {w : ℝ → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range (outputBasis n x))) :
    IsCubicSpline ((Finset.range (n + 1)).image (outputKnot x)) w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    unfold outputBasis
    split_ifs with h
    · exact ⟨by fun_prop, fun y _ => ⟨Polynomial.X ^ ((i : ℕ) + 1),
        (Polynomial.natDegree_X_pow_le _).trans (by omega), .of_forall fun z => by simp⟩⟩
    · exact isCubicSpline_truncatedCube
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  | zero => exact ⟨contDiff_const, fun y _ => ⟨0, by simp, .of_forall fun z => by simp⟩⟩
  | add u v _ _ iu iv =>
    refine ⟨iu.contDiff.add iv.contDiff, fun y hy => ?_⟩
    obtain ⟨p, hp, ep⟩ := iu.eventuallyEq y hy
    obtain ⟨q, hq, eq⟩ := iv.eventuallyEq y hy
    refine ⟨p + q, (Polynomial.natDegree_add_le _ _).trans (max_le hp hq), ?_⟩
    filter_upwards [ep, eq] with z h1 h2
    simp [h1, h2]
  | smul a u _ iu =>
    refine ⟨iu.contDiff.const_smul a, fun y hy => ?_⟩
    obtain ⟨p, hp, ep⟩ := iu.eventuallyEq y hy
    refine ⟨Polynomial.C a * p, (Polynomial.natDegree_C_mul_le _ _).trans hp, ?_⟩
    filter_upwards [ep] with z h1
    simp [h1]

/-- **The operator is exact on the whole column only for a constant fit**, for any number of layers.
The program always prescribes zero slope at both ends. -/
theorem layerIntegral_exact_iff (hx : IsLevels n x) {y : Fin (n + 4) → ℝ}
    (h0 : y ⟨0, by omega⟩ = 0) (h1 : y ⟨n + 3, by omega⟩ = 0) :
    (∀ s ∈ Icc (0 : ℝ) 1, layerIntegral n x y s = ∫ t in (0 : ℝ)..s, layerFit n x y t)
      ↔ ∀ s ∈ Icc (0 : ℝ) 1, layerFit n x y s = layerFit n x y 0 := by
  obtain ⟨hd, hproj, -⟩ := layerOperator_spec hx y
  refine projectedIntegral_exact_iff (fun w hw => isCubicSpline_of_mem_span hw)
    id_mem_span_outputBasis (contDiff_combination contDiff_inputBasis _) ?_ ?_ hproj
  · have := (hd ⟨0, by omega⟩).trans h0
    simpa [layerData] using this
  · have := (hd ⟨n + 3, by omega⟩).trans h1
    simpa [layerData] using this

/-- Default half levels in `η` for `N` layers (`SUVERT` with `LVFE_CENTRI`, `RVFE_ALPHA = 0`,
`RVFE_BETA = 1/2`). They do not depend on the pressure of the layers. -/
noncomputable def etaHalf (N j : ℕ) : ℝ := (j / N + (1 - Real.cos (Real.pi * (j / N))) / 2) / 2

/-- Default full levels: the middle of each layer. -/
noncomputable def etaFull (N j : ℕ) : ℝ := (etaHalf N j + etaHalf N (j + 1)) / 2

theorem etaHalf_lt {N i j : ℕ} (hij : i < j) (hj : j ≤ N) : etaHalf N i < etaHalf N j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h : (i : ℝ) / N < j / N := by gcongr
  have h0 : (0 : ℝ) ≤ i / N := by positivity
  have h1 : (j : ℝ) / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hj)
  have hπ := Real.pi_pos
  have hc : Real.cos (Real.pi * (j / N)) < Real.cos (Real.pi * (i / N)) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩
      (mul_lt_mul_of_pos_left h hπ)
  unfold etaHalf
  linarith

/-- **The default levels meet the assumption** of all theorems in this file. -/
theorem isLevels_etaFull (n : ℕ) : IsLevels n (etaFull (n + 2)) where
  pos := by
    have h : etaHalf (n + 2) 0 = 0 := by simp [etaHalf]
    have := etaHalf_lt (N := n + 2) (i := 0) (j := 1) (by omega) (by omega)
    unfold etaFull
    linarith
  lt_one := by
    have h : etaHalf (n + 2) (n + 2) = 1 := by
      have : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [etaHalf, div_self this, mul_one, Real.cos_pi]
      norm_num
    have := etaHalf_lt (N := n + 2) (i := n + 1) (j := n + 2) (by omega) (by omega)
    unfold etaFull
    linarith
  lt_succ i hi := by
    have := etaHalf_lt (N := n + 2) (i := i) (j := i + 1) (by omega) (by omega)
    have := etaHalf_lt (N := n + 2) (i := i + 1) (j := i + 2) (by omega) (by omega)
    unfold etaFull
    linarith

/-! ### The matrix without the two slope columns -/

/-- The operator for zero slope at both ends, which the program always prescribes, in the form that
`VerticalOperator` uses: column `j` is layer `j`, row `n + 2` is the surface. -/
noncomputable def layerMatrix (n : ℕ) (x : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if h : k < n + 3 ∧ j < n + 2 then layerOperator n x ⟨k, h.1⟩ ⟨j + 1, by omega⟩ else 0

/-- The data for layer values `v` and zero slope at both ends. -/
def layerValues (n : ℕ) (v : ℕ → ℝ) (i : Fin (n + 4)) : ℝ :=
  if (i : ℕ) = 0 then 0 else if (i : ℕ) = n + 3 then 0 else v (i - 1)

theorem integralAbove_layerMatrix (v : ℕ → ℝ) (k : Fin (n + 3)) :
    integralAbove (n + 2) (layerMatrix n x) v k = (layerOperator n x *ᵥ layerValues n v) k := by
  have e (j : Fin (n + 2)) : layerMatrix n x k j * v j
      = layerOperator n x k j.castSucc.succ * layerValues n v j.castSucc.succ := by
    rw [layerMatrix, dite_eq_left ⟨k.2, j.2⟩, layerValues, ite_eq_right (by simp),
      ite_eq_right (by simp; omega)]
    rfl
  have e0 : layerValues n v 0 = 0 := by simp [layerValues]
  have e1 : layerValues n v (Fin.last (n + 2)).succ = 0 := by simp [layerValues]
  rw [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, integralAbove,
    ← Fin.sum_univ_eq_sum_range (fun j => layerMatrix n x k j * v j), e0, e1, mul_zero, mul_zero,
    zero_add, add_zero]
  exact sum_congr rfl fun j _ => e j

/-- The weights of each row add up to the coordinate of its output point. -/
theorem sum_layerMatrix (hx : IsLevels n x) (k : Fin (n + 3)) :
    ∑ j ∈ range (n + 2), layerMatrix n x k j = outputPoint n x k := by
  have h := integralAbove_layerMatrix (x := x) (fun _ => 1) k
  have e : layerValues n (fun _ => 1) = fun i => 1 * layerData n x i fun _ => 1 := by
    funext i
    simp only [layerValues, layerData, deriv_const, one_mul]
  rw [e, layerOperator_const hx] at h
  simpa [integralAbove] using h

/-- With the default levels, row `k` adds up to the layers above level `k` and half of layer `k`. -/
theorem sum_layerMatrix_etaFull {k : ℕ} (hk : k < n + 2) :
    ∑ j ∈ range (n + 2), layerMatrix n (etaFull (n + 2)) k j
      = ∑ j ∈ range k, (etaHalf (n + 2) (j + 1) - etaHalf (n + 2) j)
        + (etaHalf (n + 2) (k + 1) - etaHalf (n + 2) k) / 2 := by
  rw [sum_range_sub, sum_layerMatrix (isLevels_etaFull n) ⟨k, by omega⟩, outputPoint,
    ite_eq_right (by simp; omega)]
  simp [etaFull, etaHalf]
  ring

end Bjerknes.Column

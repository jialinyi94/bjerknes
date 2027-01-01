module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Where the finite-element integral is exact

OpenIFS integrates a profile in three steps: fit a cubic spline `f` with zero slope at the top and at
the surface; integrate it; project the integral onto a space `W` of cubic splines (see
`Bjerknes.Column.TwoLevels` for the sources and the two-layer case). This file is about the last two
steps, for any number of layers and any simple interior knots.

* `projectedIntegral_exact_iff`: the result equals the integral of `f` on the whole column exactly
  when `f` is constant.

The reason is that the integral of a cubic spline is in general a quartic spline. If it is a cubic
spline, its third derivative is piecewise constant. That derivative is `f''`, which is continuous, so
it is constant, and zero slope at both ends makes it zero.

This is about the function returned by the projection. At single levels the result may still be exact
for other profiles. It says nothing about the size of the error.
-/

@[expose] public section

namespace Bjerknes.Column

open Set Filter Topology Polynomial intervalIntegral

/-- A cubic spline with simple knots `K`: twice continuously differentiable, and near every other
point a polynomial of degree at most 3. -/
structure IsCubicSpline (K : Finset ℝ) (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 g
  eventuallyEq : ∀ x ∉ K, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ g =ᶠ[𝓝 x] fun y => p.eval y

/-- `g` is the projection of the integral of `f` from the top onto `W`, in the mean-square sense over
the column. -/
structure IsProjection (W : Submodule ℝ (ℝ → ℝ)) (f g : ℝ → ℝ) : Prop where
  mem : g ∈ W
  orthogonal : ∀ w ∈ W, ∫ s in (0 : ℝ)..1, (g s - ∫ t in (0 : ℝ)..s, f t) * w s = 0

/-- If the integral of `f` is a cubic spline on the column and `f` has zero slope at both ends, then
`f` is constant. -/
theorem constant_of_integral_isCubicSpline {K : Finset ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : deriv f 0 = 0) (h1 : deriv f 1 = 0) (hg : IsCubicSpline K g)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g s = ∫ t in (0 : ℝ)..s, f t) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 := by
  have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
  have hf2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hF : deriv (fun s => ∫ t in (0 : ℝ)..s, f t) = f := by
    funext s
    exact hf.continuous.deriv_integral f 0 s
  -- the second derivative of `f` has derivative zero away from the knots
  have hz : ∀ x ∈ Ioo (0 : ℝ) 1 \ (K : Set ℝ), HasDerivAt (deriv (deriv f)) 0 x := by
    intro x hx
    obtain ⟨p, hp, hgp⟩ := hg.eventuallyEq x hx.2
    have hFp : (fun s => ∫ t in (0 : ℝ)..s, f t) =ᶠ[𝓝 x] fun y => p.eval y := by
      filter_upwards [hgp, Ioo_mem_nhds hx.1.1 hx.1.2] with y hy hy'
      rw [← hy, h y (Ioo_subset_Icc_self hy')]
    have e (q : ℝ[X]) : deriv (fun y => q.eval y) = fun y => q.derivative.eval y := by
      funext y
      exact q.deriv
    have e3 := hFp.deriv.deriv.deriv
    rw [hF, e, e, e] at e3
    have hc : p.derivative.derivative.derivative.natDegree = 0 := by
      have a1 := natDegree_derivative_le p
      have a2 := natDegree_derivative_le p.derivative
      have a3 := natDegree_derivative_le p.derivative.derivative
      omega
    rw [eq_C_of_natDegree_eq_zero hc] at e3
    simp only [eval_C] at e3
    exact (hasDerivAt_const x _).congr_of_eventuallyEq e3
  -- so it is constant, and zero because the slope of `f` is zero at both ends
  have hconst : ∀ x ∈ Icc (0 : ℝ) 1, deriv (deriv f) x = deriv (deriv f) 0 := by
    intro x hx
    have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (deriv (deriv f)) (fun _ => 0) hx.1
      K.countable_toSet hf2.continuousOn
      (fun y hy => hz y ⟨⟨hy.1.1, hy.1.2.trans_le hx.2⟩, hy.2⟩) (by simp)
    simp only [intervalIntegral.integral_zero] at this
    linarith
  have hslope : ∀ x ∈ Icc (0 : ℝ) 1, deriv f x = deriv (deriv f) 0 * x := by
    intro x hx
    have := integral_deriv_eq_sub (f := deriv f) (a := 0) (b := x)
      (fun y _ => (hf1.differentiable one_ne_zero) y) (hf2.intervalIntegrable _ _)
    rw [h0, sub_zero] at this
    rw [← this, integral_congr (g := fun _ => deriv (deriv f) 0), integral_const, sub_zero,
      smul_eq_mul, mul_comm]
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    exact hconst y ⟨hy.1, hy.2.trans hx.2⟩
  have hzero : deriv (deriv f) 0 = 0 := by
    have := hslope 1 (right_mem_Icc.2 zero_le_one)
    rw [h1, mul_one] at this
    exact this.symm
  intro s hs
  have := integral_deriv_eq_sub (f := f) (a := 0) (b := s)
    (fun y _ => (hf.differentiable two_ne_zero) y) (hf1.continuous.intervalIntegrable _ _)
  have h2 : ∫ y in (0 : ℝ)..s, deriv f y = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hs.1] at hy
    simp only [hslope y ⟨hy.1, hy.2.trans hs.2⟩, hzero, zero_mul]
  rw [h2, intervalIntegral.integral_zero] at this
  linarith

/-- A projection onto a space that contains the integral returns the integral. -/
theorem IsProjection.eq_of_mem {W : Submodule ℝ (ℝ → ℝ)} {f g G : ℝ → ℝ} (h : IsProjection W f g)
    (hc : ∀ w ∈ W, Continuous w) (hG : G ∈ W)
    (hGf : ∀ s ∈ Icc (0 : ℝ) 1, G s = ∫ t in (0 : ℝ)..s, f t) :
    ∀ s ∈ Icc (0 : ℝ) 1, g s = ∫ t in (0 : ℝ)..s, f t := by
  have hw := W.sub_mem h.mem hG
  have hi : ∫ s in (0 : ℝ)..1, (g s - G s) ^ 2 = 0 := by
    refine Eq.trans (integral_congr fun s hs => ?_) (h.orthogonal _ hw)
    rw [uIcc_of_le zero_le_one] at hs
    simp only [Pi.sub_apply, ← hGf s hs]
    ring
  have hcont : Continuous fun s => (g s - G s) ^ 2 := (hc _ hw).pow 2
  intro s hs
  by_contra hne
  have hpos : 0 < ∫ s in (0 : ℝ)..1, (g s - G s) ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun _ _ => sq_nonneg _)
      ⟨s, hs, by
        have : g s - G s ≠ 0 := sub_ne_zero.2 (by rwa [hGf s hs])
        positivity⟩
  exact hpos.ne' hi

/-- **The finite-element integral is exact only on constants.** `f` is the fitted spline, `W` the
space of cubic splines that the integral is projected onto; it contains `η` itself. -/
theorem projectedIntegral_exact_iff {K : Finset ℝ} {W : Submodule ℝ (ℝ → ℝ)} {f g : ℝ → ℝ}
    (hW : ∀ w ∈ W, IsCubicSpline K w) (hid : (fun s => s) ∈ W) (hf : ContDiff ℝ 2 f)
    (h0 : deriv f 0 = 0) (h1 : deriv f 1 = 0) (hg : IsProjection W f g) :
    (∀ s ∈ Icc (0 : ℝ) 1, g s = ∫ t in (0 : ℝ)..s, f t) ↔ ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 := by
  refine ⟨constant_of_integral_isCubicSpline hf h0 h1 (hW g hg.mem), fun hc => ?_⟩
  refine hg.eq_of_mem (fun w hw => (hW w hw).contDiff.continuous) (W.smul_mem (f 0) hid)
    fun s hs => ?_
  rw [integral_congr (g := fun _ => f 0)]
  · simp [mul_comm]
  · intro t ht
    rw [uIcc_of_le hs.1] at ht
    exact hc t ⟨ht.1, ht.2.trans hs.2⟩

end Bjerknes.Column

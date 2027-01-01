module

public import Bjerknes.Spectral.GaussianLatitudes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Bjerknes.Spectral.LegendreSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Gaussian latitudes are almost equally spaced

* `arccos_latitude_mem`: **the angle between the north pole and the Gaussian latitude `j`** (counted from 1) **lies
  between `(j - 1/2) * π / (N + 1/2)` and `j * π / (N + 1/2)`**, for `N` latitudes.

This is classical (Szegő, *Orthogonal Polynomials*, section 6.21). The proof compares the differential equation of
`√(sin θ) * P (cos θ)` with that of a sine of frequency `N + 1/2`. OpenIFS uses such estimates as a first guess for the
row in which a point lies (`LASCAW`).
-/

@[expose] public section

namespace Bjerknes.Spectral

open Real Set Polynomial

/-- The comparison function: `u' * v - u * v'` for `u = √(sin θ) * f (cos θ)` and `v = sin (ν * (θ - a))`. -/
private noncomputable def wronskian (f : ℝ[X]) (ν a θ : ℝ) : ℝ :=
  √(sin θ) * (-sin θ * (derivative f).eval (cos θ)) * sin (ν * (θ - a))
    + cos θ * f.eval (cos θ) * (sin (ν * (θ - a)) / √(sin θ)) / 2
    - √(sin θ) * f.eval (cos θ) * (ν * cos (ν * (θ - a)))

variable {f : ℝ[X]} {n : ℕ}

private theorem hasDerivAt_wronskian (ode : (1 - X ^ 2) * derivative (derivative f)
    = 2 * X * derivative f - C (n * (n + 1) : ℝ) * f) (a : ℝ) {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    HasDerivAt (wronskian f (n + 1 / 2) a)
      (-(√(sin θ) * f.eval (cos θ) * sin ((n + 1 / 2) * (θ - a)) / (4 * sin θ ^ 2))) θ := by
  have s := sin_pos_of_pos_of_lt_pi h.1 h.2
  have r0 := sqrt_pos.2 s
  have rr := sq_sqrt s.le
  have e := congrArg (eval (cos θ)) ode
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_ofNat] at e
  have hr := (hasDerivAt_sin θ).sqrt s.ne'
  have hf := (f.hasDerivAt (cos θ)).comp θ (hasDerivAt_cos θ)
  have hd := ((derivative f).hasDerivAt (cos θ)).comp θ (hasDerivAt_cos θ)
  have ha := ((hasDerivAt_id θ).sub_const a).const_mul ((n : ℝ) + 1 / 2)
  have hv := ha.sin
  have hw := ha.cos
  have all := (((hr.mul ((hasDerivAt_sin θ).neg.mul hd)).mul hv).add
    ((((hasDerivAt_cos θ).mul hf).mul (hv.div hr r0.ne')).div_const 2)).sub
    ((hr.mul hf).mul (hw.const_mul ((n : ℝ) + 1 / 2)))
  refine all.congr_deriv ?_
  have c2 := sin_sq_add_cos_sq θ
  simp only [Function.comp, id, Pi.mul_apply, Pi.neg_apply, Pi.div_apply]
  generalize √(sin θ) = r at r0 rr ⊢
  rw [← rr] at c2 ⊢
  generalize sin ((n + 1 / 2) * (θ - a)) = S
  generalize cos ((n + 1 / 2) * (θ - a)) = C'
  field_simp
  linear_combination (16 * r ^ 4 * S) * e
    + (16 * r ^ 4 * S * eval (cos θ) (derivative (derivative f)) - 4 * eval (cos θ) f * S) * c2

/-- At the pole the comparison function is continuous from the right, although it contains a division by zero there. -/
private theorem continuousAt_wronskian {ν : ℝ} (hν : 0 ≤ ν) : ContinuousWithinAt (wronskian f ν 0) (Ici 0) 0 := by
  have quotient : ContinuousWithinAt (fun θ => sin (ν * (θ - 0)) / √(sin θ)) (Ici 0) 0 := by
    have bound : Filter.Tendsto (fun θ => ν * (π / 2) * √(sin θ)) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have : Continuous fun θ => ν * (π / 2) * √(sin θ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, sin_zero, sqrt_zero, div_zero]
    refine squeeze_zero_norm' ?_ bound
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos pi_pos))] with θ h0 h1
    have h0 : 0 ≤ θ := h0
    have j := mul_le_sin h0 (le_of_lt h1)
    have s0 : 0 ≤ sin θ := le_trans (by positivity) j
    have t : θ ≤ π / 2 * sin θ := by
      calc θ = π / 2 * (2 / π * θ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left j (by positivity)
    rw [sub_zero, norm_div, norm_of_nonneg (sqrt_nonneg _), norm_eq_abs]
    refine div_le_of_le_mul₀ (sqrt_nonneg _) (by positivity) ?_
    rw [mul_assoc, mul_self_sqrt s0, mul_assoc]
    refine (abs_sin_le_abs (x := ν * θ)).trans ?_
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left t hν
  have e (g : ℝ[X]) : ContinuousWithinAt (fun θ => g.eval (cos θ)) (Ici 0) 0 :=
    (g.continuous.comp continuous_cos).continuousWithinAt
  have s : ContinuousWithinAt (fun θ => √(sin θ)) (Ici 0) 0 := by fun_prop
  have c (g : ℝ → ℝ) (h : Continuous g) : ContinuousWithinAt g (Ici 0) 0 := h.continuousWithinAt
  exact (((s.mul ((c (fun θ => -sin θ) (by fun_prop)).mul (e _))).mul (c (fun θ => sin (ν * (θ - 0))) (by fun_prop))).add
    (((c cos continuous_cos).mul (e f)).mul quotient |>.div_const 2)).sub
    ((s.mul (e f)).mul (c (fun θ => ν * cos (ν * (θ - 0))) (by fun_prop)))

/-- Between two neighbouring zeros of the sine there is a zero of the polynomial. -/
private theorem exists_zero (ode : (1 - X ^ 2) * derivative (derivative f)
    = 2 * X * derivative f - C (n * (n + 1) : ℝ) * f) {k : ℕ} (hk : k < n) :
    ∃ θ ∈ Ioo (k * (π / (n + 1 / 2))) ((k + 1) * (π / (n + 1 / 2))), f.eval (cos θ) = 0 := by
  have hν : (0 : ℝ) < n + 1 / 2 := by positivity
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  set p := π / ((n : ℝ) + 1 / 2) with hp
  have p0 : 0 < p := div_pos pi_pos hν
  have νp : ((n : ℝ) + 1 / 2) * p = π := by rw [hp]; field_simp
  have a0 : 0 ≤ k * p := by positivity
  have bπ : (k + 1) * p < π := by
    rw [← νp]; exact mul_lt_mul_of_pos_right (by linarith) p0
  have ab : k * p < (k + 1) * p := by linarith
  by_contra! hne
  have cont : Continuous fun θ => f.eval (cos θ) := f.continuous.comp continuous_cos
  -- The polynomial keeps its sign. It is enough to look at one sign.
  have key : ∀ g : ℝ[X], ((1 - X ^ 2) * derivative (derivative g)
      = 2 * X * derivative g - C (n * (n + 1) : ℝ) * g) →
      ¬ ∀ θ ∈ Ioo (k * p) ((k + 1) * p), 0 < g.eval (cos θ) := by
    intro g ode pos
    have gc : Continuous fun θ => g.eval (cos θ) := g.continuous.comp continuous_cos
    have pos' : ∀ θ ∈ Icc (k * p) ((k + 1) * p), 0 ≤ g.eval (cos θ) := fun θ hθ => by
      have : closure (Ioo (k * p) ((k + 1) * p)) ⊆ {θ | 0 ≤ g.eval (cos θ)} :=
        closure_minimal (fun θ h => (pos θ h).le) (isClosed_le continuous_const gc)
      rw [closure_Ioo ab.ne] at this
      exact this hθ
    have wc : ContinuousOn (wronskian g (n + 1 / 2) (k * p)) (Icc (k * p) ((k + 1) * p)) := by
      intro θ hθ
      rcases eq_or_lt_of_le (a0.trans hθ.1) with h0 | h0
      · rw [← h0, show (k : ℝ) * p = 0 from le_antisymm (h0 ▸ hθ.1) a0]
        exact (continuousAt_wronskian hν.le).mono fun _ h => h.1
      · exact (hasDerivAt_wronskian ode _ ⟨h0, hθ.2.trans_lt bπ⟩).continuousAt.continuousWithinAt
    have anti := strictAntiOn_of_deriv_neg (convex_Icc _ _) wc fun θ hθ => by
      rw [interior_Icc] at hθ
      have h0 : θ ∈ Ioo 0 π := ⟨a0.trans_lt hθ.1, hθ.2.trans bπ⟩
      rw [(hasDerivAt_wronskian ode _ h0).deriv, neg_lt_zero]
      have s := sin_pos_of_pos_of_lt_pi h0.1 h0.2
      have v : 0 < sin ((n + 1 / 2) * (θ - k * p)) := by
        refine sin_pos_of_pos_of_lt_pi (mul_pos hν (by linarith [hθ.1])) ?_
        rw [← νp]
        exact mul_lt_mul_of_pos_left (by linarith [hθ.2]) hν
      have := pos θ hθ
      positivity
    have w := anti (left_mem_Icc.2 ab.le) (right_mem_Icc.2 ab.le) ab
    have ga := pos' _ (left_mem_Icc.2 ab.le)
    have gb := pos' _ (right_mem_Icc.2 ab.le)
    simp only [wronskian, sub_self, mul_zero, sin_zero, cos_zero, zero_div, add_zero, zero_sub, mul_one,
      show (k + 1) * p - k * p = p by ring, νp, sin_pi, cos_pi, mul_neg, neg_neg] at w
    have l : 0 ≤ √(sin (k * p)) * g.eval (cos (k * p)) * (n + 1 / 2) := by positivity
    have r : 0 ≤ √(sin ((k + 1) * p)) * g.eval (cos ((k + 1) * p)) * (n + 1 / 2) := by positivity
    linarith
  have conn := (isPreconnected_Ioo (a := k * p) (b := (k + 1) * p))
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 ab
  rcases lt_or_gt_of_ne (hne m hm) with h | h
  · refine key (-f) (by simp only [derivative_neg]; linear_combination -ode) fun θ hθ => ?_
    rw [eval_neg, neg_pos]
    by_contra! h'
    obtain ⟨z, hz, e⟩ := conn.intermediate_value hm hθ cont.continuousOn ⟨h.le, h'⟩
    exact hne z hz e
  · refine key f ode fun θ hθ => ?_
    by_contra! h'
    obtain ⟨z, hz, e⟩ := conn.intermediate_value hθ hm cont.continuousOn ⟨h', h.le⟩
    exact hne z hz e

variable {N : ℕ}

private theorem arccos_latitude_aux (j : Fin N) : arccos (latitude N j)
    ∈ Ioo (j * (π / (N + 1 / 2))) ((j + 1) * (π / (N + 1 / 2))) := by
  have ode := legendrePoly_ode (m := 0) N
  choose θ hθ h0 using fun k : Fin N => exists_zero (f := legendrePoly 0 N) (n := N)
    (by rw [ode]; push_cast; simp only [map_mul, map_add, map_one, map_zero, map_ofNat]; ring) k.2
  set p := π / ((N : ℝ) + 1 / 2) with hp
  have p0 : 0 < p := by positivity
  have mem (k : Fin N) : θ k ∈ Icc 0 π := by
    have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    refine ⟨le_trans (by positivity) (hθ k).1.le, (hθ k).2.le.trans ?_⟩
    rw [show π = (N + 1 / 2) * p by rw [hp]; field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) p0.le
  have anti : StrictAnti fun k => cos (θ k) := fun i k hik => by
    refine strictAntiOn_cos (mem i) (mem k) ((hθ i).2.trans_le (le_trans ?_ (hθ k).1.le))
    have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hik
    exact mul_le_mul_of_nonneg_right this p0.le
  have e := (existsUnique_isGaussian N).unique ⟨anti, h0⟩ (isGaussian_latitude N)
  rw [← e, arccos_cos (mem j).1 (mem j).2]
  exact hθ j

/-- **The Gaussian latitudes are almost equally spaced.** The row `j` counts from 0 here. -/
theorem arccos_latitude_mem (j : Fin N) : arccos (latitude N j)
    ∈ Ioo ((j + 1 / 2) * (π / (N + 1 / 2))) ((j + 1) * (π / (N + 1 / 2))) := by
  refine ⟨?_, (arccos_latitude_aux j).2⟩
  have h := (arccos_latitude_aux j.rev).2
  rw [latitude_rev, arccos_neg, Fin.val_rev, Nat.cast_sub (by omega)] at h
  have : π = (N + 1 / 2) * (π / (N + 1 / 2)) := by field_simp
  push_cast at h
  linarith

end Bjerknes.Spectral

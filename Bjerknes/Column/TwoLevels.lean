module

public import Bjerknes.Column.VerticalOperator
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The finite-element integral of OpenIFS with two layers

OpenIFS builds its integral operator in `SUNH_VERTFESPLINE` and `SUVERTFEB` (`arpifs/setup/`,
CY48R1.1). With the default settings (`NVFE_TYPE = 3`, `NVFE_INTBC = 3`, `LVFE_ECMWF = .FALSE.`,
`LVFE_FIX_ORDER = .TRUE.`, `LVFE_APPROX = .FALSE.`) it does the following.

1. Fit a cubic spline `f` to the layer values, with zero slope at the top and at the surface.
2. Integrate it from the top.
3. Project the integral onto cubic splines `g` that vanish at the top: the error is orthogonal to
   all of them.
4. Evaluate `g` at the middle of each layer and at the surface.

With two layers, `f` has no interior knot and `g` has one, at 1/2. The B-splines of the code are
replaced here by powers and one truncated power, which span the same spaces. The code then works in
floating point; here everything is exact.

* `twoLevel_integral`: the operator is the matrix `twoLevelMatrix`.
* `twoLevel_not_integratesByParts`: so the construction does not integrate by parts.
* `twoLevel_energy_conversion_fails`, `twoLevel_energy_identity_fails`.

`SUVERT` builds the operator for two layers or more, so this is the smallest case.
With the default choice of `eta` the two layers always have equal thickness in `eta`. These results refute the identities for the
construction in general; they say nothing about the size of the error at operational resolution.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset intervalIntegral

/-- Step 1: a cubic on the whole column. -/
def cubic (c : Fin 4 → ℝ) (s : ℝ) : ℝ := c 0 + c 1 * s + c 2 * s ^ 2 + c 3 * s ^ 3

/-- Step 3: a cubic spline with one knot at 1/2 that vanishes at 0. -/
noncomputable def spline (b : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  b 0 * s + b 1 * s ^ 2 + b 2 * s ^ 3 + b 3 * max (s - 1 / 2) 0 ^ 3

/-- `spline b` is the projection of the integral of `cubic c`. -/
def IsProjectedIntegral (c b : Fin 4 → ℝ) : Prop :=
  ∀ v : Fin 4 → ℝ, ∫ s in (0 : ℝ)..1, (spline b s - ∫ t in (0 : ℝ)..s, cubic c t) * spline v s = 0

/-- Where the operator is evaluated: the middle of each layer, then the surface. -/
noncomputable def twoLevelPoint : ℕ → ℝ
  | 0 => 1 / 4
  | 1 => 3 / 4
  | _ => 1

/-- The integral operator for two layers of equal thickness. -/
noncomputable def twoLevelMatrix : ℕ → ℕ → ℝ
  | 0, 0 => 81129 / 283360
  | 0, 1 => -10289 / 283360
  | 1, 0 => 21717 / 40480
  | 1, 1 => 8643 / 40480
  | 2, 0 => 1767 / 3542
  | 2, 1 => 1775 / 3542
  | _, _ => 0

private theorem integral_sum_mul_sum (m n : ℕ) (p q : ℕ → ℝ) (a b : ℝ) :
    ∫ s in a..b, (∑ i ∈ range m, p i * s ^ i) * ∑ j ∈ range n, q j * s ^ j
      = ∑ i ∈ range m, ∑ j ∈ range n,
          p i * q j * ((b ^ (i + j + 1) - a ^ (i + j + 1)) / ((i + j : ℕ) + 1)) := by
  simp only [sum_mul_sum]
  rw [integral_finsetSum fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine sum_congr rfl fun j _ => ?_
  rw [← integral_pow, ← integral_const_mul]
  exact integral_congr fun s _ => by ring

private theorem integral_cubic (c : Fin 4 → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, cubic c t
      = c 0 * s + c 1 * s ^ 2 / 2 + c 2 * s ^ 3 / 3 + c 3 * s ^ 4 / 4 := by
  have h := integral_sum_mul_sum 4 1 (fun i => [c 0, c 1, c 2, c 3].getD i 0) (fun _ => 1) 0 s
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  rw [show cubic c = fun t => c 0 + c 1 * t + c 2 * t ^ 2 + c 3 * t ^ 3 from rfl, h]
  ring

/-- The projection condition as a bilinear form in the coefficients. -/
private theorem integral_eq (c b v : Fin 4 → ℝ) :
    ∫ s in (0 : ℝ)..1, (spline b s - ∫ t in (0 : ℝ)..s, cubic c t) * spline v s
      = v 0 * (b 0 / 3 + b 1 / 4 + b 2 / 5 + 9 / 640 * b 3
            - (c 0 / 3 + c 1 / 8 + c 2 / 15 + c 3 / 24))
        + v 1 * (b 0 / 4 + b 1 / 5 + b 2 / 6 + 49 / 3840 * b 3
            - (c 0 / 4 + c 1 / 10 + c 2 / 18 + c 3 / 28))
        + v 2 * (b 0 / 5 + b 1 / 6 + b 2 / 7 + 209 / 17920 * b 3
            - (c 0 / 5 + c 1 / 12 + c 2 / 21 + c 3 / 32))
        + v 3 * (9 / 640 * b 0 + 49 / 3840 * b 1 + 209 / 17920 * b 2 + b 3 / 896
            - (9 / 640 * c 0 + 49 / 7680 * c 1 + 209 / 53760 * c 2 + 769 / 286720 * c 3)) := by
  have hc : Continuous fun s => (spline b s - (c 0 * s + c 1 * s ^ 2 / 2 + c 2 * s ^ 3 / 3
      + c 3 * s ^ 4 / 4)) * spline v s := by
    unfold spline
    fun_prop
  simp only [integral_cubic]
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1)]
  have h1 := integral_sum_mul_sum 5 4
    (fun i => [0, b 0 - c 0, b 1 - c 1 / 2, b 2 - c 2 / 3, -c 3 / 4].getD i 0)
    (fun i => [0, v 0, v 1, v 2].getD i 0) 0 (1 / 2)
  have h2 := integral_sum_mul_sum 5 4
    (fun i => [-b 3 / 8, b 0 - c 0 + 3 / 4 * b 3, b 1 - c 1 / 2 - 3 / 2 * b 3,
      b 2 - c 2 / 3 + b 3, -c 3 / 4].getD i 0)
    (fun i => [-v 3 / 8, v 0 + 3 / 4 * v 3, v 1 - 3 / 2 * v 3, v 2 + v 3].getD i 0) (1 / 2) 1
  rw [integral_congr (g := fun s => (∑ i ∈ range 5,
      [0, b 0 - c 0, b 1 - c 1 / 2, b 2 - c 2 / 3, -c 3 / 4].getD i 0 * s ^ i)
      * ∑ j ∈ range 4, [0, v 0, v 1, v 2].getD j 0 * s ^ j), h1,
    integral_congr (g := fun s => (∑ i ∈ range 5,
      [-b 3 / 8, b 0 - c 0 + 3 / 4 * b 3, b 1 - c 1 / 2 - 3 / 2 * b 3,
        b 2 - c 2 / 3 + b 3, -c 3 / 4].getD i 0 * s ^ i)
      * ∑ j ∈ range 4, [-v 3 / 8, v 0 + 3 / 4 * v 3, v 1 - 3 / 2 * v 3, v 2 + v 3].getD j 0
        * s ^ j), h2]
  · simp only [sum_range_succ, sum_range_zero]
    norm_num
    ring
  · intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have : max (s - 1 / 2) 0 = s - 1 / 2 := max_eq_left (by linarith [hs.1])
    simp only [spline, this, sum_range_succ, sum_range_zero, List.getD_cons_zero,
      List.getD_cons_succ]
    ring
  · intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    have : max (s - 1 / 2) 0 = 0 := max_eq_right (by linarith [hs.2])
    simp only [spline, this, sum_range_succ, sum_range_zero, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

private theorem deriv_cubic (c : Fin 4 → ℝ) (s : ℝ) :
    deriv (cubic c) s = c 1 + 2 * c 2 * s + 3 * c 3 * s ^ 2 := by
  have h : HasDerivAt (cubic c) (c 1 * 1 + c 2 * (2 * s) + c 3 * (3 * s ^ 2)) s := by
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    exact ((((hasDerivAt_id s).const_mul (c 1)).const_add (c 0)).add (h2.const_mul (c 2))).add
      (h3.const_mul (c 3))
  rw [h.deriv]
  ring

/-- The projection exists and is unique. -/
theorem isProjectedIntegral_iff {c b : Fin 4 → ℝ} (h0 : deriv (cubic c) 0 = 0)
    (h1 : deriv (cubic c) 1 = 0) :
    IsProjectedIntegral c b ↔ b 0 = c 0 - 67 / 9660 * c 2 ∧ b 1 = 109 / 1610 * c 2 ∧
      b 2 = 389 / 2760 * c 2 ∧ b 3 = -32 / 115 * c 2 := by
  rw [deriv_cubic] at h0 h1
  have hc1 : c 1 = 0 := by linarith
  have hc3 : c 3 = -2 / 3 * c 2 := by linarith
  simp only [IsProjectedIntegral, integral_eq, hc1, hc3]
  constructor
  · intro h
    have e0 := h ![1, 0, 0, 0]
    have e1 := h ![0, 1, 0, 0]
    have e2 := h ![0, 0, 1, 0]
    have e3 := h ![0, 0, 0, 1]
    simp at e0 e1 e2 e3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3⟩ v
    rw [h0, h1, h2, h3]
    ring

/-- **The two-layer operator.** Steps 1 to 4 multiply the layer values by `twoLevelMatrix`. -/
theorem twoLevel_integral {c b : Fin 4 → ℝ} (h0 : deriv (cubic c) 0 = 0)
    (h1 : deriv (cubic c) 1 = 0) (hb : IsProjectedIntegral c b) :
    ∀ k ≤ 2, spline b (twoLevelPoint k)
      = integralAbove 2 twoLevelMatrix (fun j => cubic c (twoLevelPoint j)) k := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := (isProjectedIntegral_iff h0 h1).1 hb
  rw [deriv_cubic] at h0 h1
  have hc1 : c 1 = 0 := by linarith
  have hc3 : c 3 = -2 / 3 * c 2 := by linarith
  intro k hk
  interval_cases k <;>
  · simp only [spline, integralAbove, sum_range_succ, sum_range_zero, twoLevelMatrix,
      twoLevelPoint, cubic, hb0, hb1, hb2, hb3, hc1, hc3]
    norm_num [max_def]
    ring

/-- Steps 1 to 3 can be carried out for any two layer values. -/
theorem exists_isProjectedIntegral (x₀ x₁ : ℝ) :
    ∃ c b : Fin 4 → ℝ, deriv (cubic c) 0 = 0 ∧ deriv (cubic c) 1 = 0 ∧
      cubic c (1 / 4) = x₀ ∧ cubic c (3 / 4) = x₁ ∧ IsProjectedIntegral c b := by
  let d := 48 / 11 * (x₁ - x₀)
  let c : Fin 4 → ℝ := ![x₀ - 5 / 96 * d, 0, d, -2 / 3 * d]
  have h0 : deriv (cubic c) 0 = 0 := by rw [deriv_cubic]; simp [c]
  have h1 : deriv (cubic c) 1 = 0 := by rw [deriv_cubic]; simp [c]; ring
  refine ⟨c, ![c 0 - 67 / 9660 * c 2, 109 / 1610 * c 2, 389 / 2760 * c 2, -32 / 115 * c 2],
    h0, h1, ?_, ?_, (isProjectedIntegral_iff h0 h1).2 (by simp)⟩
  · simp [cubic, c, d]; ring
  · simp [cubic, c, d]; ring

/-- The finite-element operator does not integrate by parts. -/
theorem twoLevel_not_integratesByParts : ¬ IntegratesByParts 2 twoLevelMatrix := by
  intro h
  have := h 0 (by norm_num) 0 (by norm_num)
  norm_num [twoLevelMatrix] at this

/-- So energy conversion is not exact, for example in isothermal air with divergence only in the
top layer. Both layers have thickness 1/2 in `eta`, so `r = 2`. -/
theorem twoLevel_energy_conversion_fails {R phis T : ℝ} {δ : ℕ → ℝ} (hR : 0 < R) (hT : 0 < T)
    (hδ : ∀ i < 2, 0 < δ i) :
    let D : ℕ → ℝ := fun k => if k = 0 then 1 else 0
    ∑ k ∈ range 2, twoLevelMatrix 2 k * (D k * 2)
        * operatorGeopotential 2 twoLevelMatrix R phis (fun _ => 2) (fun _ => T) δ k
      ≠ phis * integralAbove 2 twoLevelMatrix (fun k => D k * 2) 2
        + ∑ j ∈ range 2, twoLevelMatrix 2 j * (R * T * δ j * 2)
            * integralAbove 2 twoLevelMatrix (fun k => D k * 2) j := by
  intro D h
  rw [energy_conversion_error, add_eq_left] at h
  simp [D, sum_range_succ, twoLevelMatrix] at h
  nlinarith [mul_pos (mul_pos hR hT) (hδ 0 (by norm_num)),
    mul_pos (mul_pos hR hT) (hδ 1 (by norm_num))]

/-- The stored-energy identity fails too, for isothermal air on pure sigma levels: both layers have
half the surface pressure, and the operator gives the pressure of each layer. -/
theorem twoLevel_energy_identity_fails {R phis ps T : ℝ} (hR : 0 < R) (hT : 0 < T) (hps : 0 < ps) :
    ∑ k ∈ range 2, twoLevelMatrix 2 k * (ps / 2 * 2)
        * operatorGeopotential 2 twoLevelMatrix R phis (fun _ => 2) (fun _ => T)
            (fun i => ps / 2 / integralAbove 2 twoLevelMatrix (fun _ => ps / 2 * 2) i) k
      ≠ phis * ps + ∑ j ∈ range 2, twoLevelMatrix 2 j * (ps / 2 * 2) * (R * T) := by
  have h0 : integralAbove 2 twoLevelMatrix (fun _ => ps / 2 * 2) 0 = ps / 4 := by
    simp only [integralAbove, sum_range_succ, sum_range_zero, twoLevelMatrix]
    ring
  have h1 : integralAbove 2 twoLevelMatrix (fun _ => ps / 2 * 2) 1 = 3 * ps / 4 := by
    simp only [integralAbove, sum_range_succ, sum_range_zero, twoLevelMatrix]
    ring
  have e0 : ps / 2 / (ps / 4) = 2 := by field_simp; norm_num
  have e1 : ps / 2 / (3 * ps / 4) = 2 / 3 := by field_simp; norm_num
  intro h
  simp only [sum_range_succ, sum_range_zero, operatorGeopotential, integralBelow] at h
  simp only [integralAbove, sum_range_succ, sum_range_zero] at h h0 h1
  simp only [h0, h1, e0, e1] at h
  simp only [twoLevelMatrix] at h
  nlinarith [mul_pos (mul_pos hR hT) hps]

end Bjerknes.Column

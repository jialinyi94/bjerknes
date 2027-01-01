module

public import Bjerknes.Column.VerticalOperator
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The vertical matrix of the semi-implicit scheme

OpenIFS treats the fast gravity waves implicitly, for small changes around an isothermal reference
column with temperature `Tr` (`SITR`) and surface pressure `pr` (`SIPR`). Two linear operators describe
them (`arpifs/adiab/`, CY48R1.1, branch `LVERTFE = .TRUE.`):

* `SITNU` gives the changes of temperature and of the logarithm of surface pressure that a divergence
  causes, with the opposite sign: the program subtracts them, times half the time step;
* `SIGAM` gives the change of geopotential, plus `R Tr` times that of the logarithm of surface pressure.

`SUBMAT` composes them to the matrix `B` (`SIB`), here `siOperator`. The divergence after the step
solves `D - c B D = known`, where `c ≤ 0` (`ZBDT2 * RLAPDI`) depends on the horizontal scale and is 0
for the global mean. This leaves out the implicit Coriolis terms, which are on by default (`LIMPF`); see
`ImplicitCoriolis`.

* `siOperator_form`: with the weights of the vertical integral, `B` is a sum of squares plus what the
  energy conversion of the column leaves over.
* `siOperator_symm`, `siOperator_nonneg`: so if the integral matrix satisfies the discrete integration
  by parts of `VerticalOperator`, then `B` is symmetric and not negative in these weights.
* `siSystem_injective`: whenever the form of `B` is not negative and every layer has a positive weight,
  the system has at most one solution,
  for every `c ≤ 0`.
* `isUnit_siSystem`: and its matrix is invertible, so it has exactly one.

The finite elements of OpenIFS do not integrate by parts exactly, so the symmetry argument does not
apply to them. For two layers `B` is not symmetric (`BjerknesTest/SemiImplicitMatrix.lean`). The program computes its eigenvalues and stops if one is not real (`SUSI`).

The definitions are for any field, so they can be evaluated with rational numbers.
-/

@[expose] public section

namespace Bjerknes.Dynamics

open Finset Bjerknes.Column

section Definitions

variable {K : Type*} [Field K]

/-- Change of temperature in layer `k` from the divergence `D` (`PT` in `SITNU`). `dp` and `p` are the
thickness and the full-level pressure of the reference column (`SIDELP`, `SITLAF`), `κ` is `RKAPPA`. -/
def siTemperature (n : ℕ) (M : ℕ → ℕ → K) (κ Tr : K) (r dp p D : ℕ → K) (k : ℕ) : K :=
  κ * Tr * integralAbove n M (fun j => D j * dp j * r j) k / p k

/-- Change of the logarithm of surface pressure from the divergence `D` (`PSP` in `SITNU`). -/
def siPressure (n : ℕ) (M : ℕ → ℕ → K) (pr : K) (r dp D : ℕ → K) : K :=
  integralAbove n M (fun j => D j * dp j * r j) n / pr

/-- Geopotential plus pressure term in layer `k` from the temperature `T` and the logarithm of surface
pressure `q` (`PD` in `SIGAM`). `δ` is `SILNPR`. -/
def siGeopotential (n : ℕ) (M : ℕ → ℕ → K) (R Tr : K) (r δ T : ℕ → K) (q : K) (k : ℕ) : K :=
  integralBelow n M (fun j => R * T j * δ j * r j) k + q * (R * Tr)

/-- The operator `B` (`SIB`, built by `SUBMAT`), applied to the divergence `D`. -/
def siOperator (n : ℕ) (M : ℕ → ℕ → K) (R κ Tr pr : K) (r dp p D : ℕ → K) : ℕ → K :=
  siGeopotential n M R Tr r (fun j => dp j / p j) (siTemperature n M κ Tr r dp p D)
    (siPressure n M pr r dp D)

end Definitions

variable {n : ℕ} {M : ℕ → ℕ → ℝ} {R κ Tr pr : ℝ} {r dp p : ℕ → ℝ}

/-- `SIGAM` is the geopotential of `GPGEO` for the temperature change, plus the pressure term. -/
theorem siGeopotential_eq (δ T : ℕ → ℝ) (q : ℝ) (k : ℕ) :
    siGeopotential n M R Tr r δ T q k = operatorGeopotential n M R (q * (R * Tr)) r T δ k := by
  rw [siGeopotential, operatorGeopotential, add_comm]

/-- Weight of layer `k` in the vertical integral of a quantity per unit of mass. -/
def layerWeight (n : ℕ) (M : ℕ → ℕ → ℝ) (r dp : ℕ → ℝ) (k : ℕ) : ℝ := M n k * (dp k * r k)

/-- What is left over in the energy conversion between the divergences `E` and `D`. -/
noncomputable def siRemainder (n : ℕ) (M : ℕ → ℕ → ℝ) (R κ Tr : ℝ) (r dp p E D : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range n, ∑ j ∈ range n, (M n k * M n j - M n k * M k j - M n j * M j k)
    * (E k * dp k * r k * (R * siTemperature n M κ Tr r dp p D j * (dp j / p j) * r j))

/-- **The weighted form of `B`** is a symmetric sum of products plus the remainder of the energy
conversion. -/
theorem siOperator_form (hκ : κ ≠ 0) (hT : Tr ≠ 0) (hpr : pr ≠ 0) (hp : ∀ j < n, p j ≠ 0)
    (E D : ℕ → ℝ) :
    ∑ k ∈ range n, layerWeight n M r dp k * E k * siOperator n M R κ Tr pr r dp p D k
      = R / (κ * Tr) * ∑ j ∈ range n, layerWeight n M r dp j
            * (siTemperature n M κ Tr r dp p E j * siTemperature n M κ Tr r dp p D j)
        + R * Tr * pr * (siPressure n M pr r dp E * siPressure n M pr r dp D)
        + siRemainder n M R κ Tr r dp p E D := by
  have h := energy_conversion_error n M R (siPressure n M pr r dp D * (R * Tr)) r
    (siTemperature n M κ Tr r dp p D) (fun j => dp j / p j) fun k => E k * dp k
  have e1 : ∑ k ∈ range n, layerWeight n M r dp k * E k * siOperator n M R κ Tr pr r dp p D k
      = ∑ k ∈ range n, M n k * (E k * dp k * r k) * operatorGeopotential n M R
          (siPressure n M pr r dp D * (R * Tr)) r (siTemperature n M κ Tr r dp p D)
          (fun j => dp j / p j) k :=
    sum_congr rfl fun k _ => by
      rw [siOperator, siGeopotential_eq, layerWeight]
      ring
  have e2 : integralAbove n M (fun k => E k * dp k * r k) n = pr * siPressure n M pr r dp E := by
    rw [siPressure]
    field_simp
  have e3 : ∑ j ∈ range n, M n j * (R * siTemperature n M κ Tr r dp p D j * (dp j / p j) * r j)
        * integralAbove n M (fun k => E k * dp k * r k) j
      = R / (κ * Tr) * ∑ j ∈ range n, layerWeight n M r dp j
            * (siTemperature n M κ Tr r dp p E j * siTemperature n M κ Tr r dp p D j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := hp j (mem_range.1 hj)
    rw [siTemperature.eq_def n M κ Tr r dp p E, layerWeight]
    field_simp
  rw [e1, h, e2, e3, siRemainder]
  ring

theorem siRemainder_eq_zero (h : IntegratesByParts n M) (E D : ℕ → ℝ) :
    siRemainder n M R κ Tr r dp p E D = 0 :=
  sum_eq_zero fun k hk => sum_eq_zero fun j hj => by
    rw [h k (mem_range.1 hk) j (mem_range.1 hj)]
    ring

/-- **`B` is symmetric** in the weights of the vertical integral if the matrix integrates by parts. -/
theorem siOperator_symm (h : IntegratesByParts n M) (hκ : κ ≠ 0) (hT : Tr ≠ 0) (hpr : pr ≠ 0)
    (hp : ∀ j < n, p j ≠ 0) (E D : ℕ → ℝ) :
    ∑ k ∈ range n, layerWeight n M r dp k * E k * siOperator n M R κ Tr pr r dp p D k
      = ∑ k ∈ range n, layerWeight n M r dp k * D k * siOperator n M R κ Tr pr r dp p E k := by
  rw [siOperator_form hκ hT hpr hp, siOperator_form hκ hT hpr hp, siRemainder_eq_zero h,
    siRemainder_eq_zero h]
  simp only [mul_comm]

/-- **`B` is not negative** in these weights if the matrix integrates by parts. -/
theorem siOperator_nonneg (h : IntegratesByParts n M) (hR : 0 ≤ R) (hκ : 0 < κ) (hT : 0 < Tr)
    (hpr : 0 < pr) (hp : ∀ j < n, p j ≠ 0) (hw : ∀ j < n, 0 ≤ layerWeight n M r dp j) (D : ℕ → ℝ) :
    0 ≤ ∑ k ∈ range n, layerWeight n M r dp k * D k * siOperator n M R κ Tr pr r dp p D k := by
  rw [siOperator_form hκ.ne' hT.ne' hpr.ne' hp, siRemainder_eq_zero h, add_zero]
  have : 0 ≤ ∑ j ∈ range n, layerWeight n M r dp j
      * (siTemperature n M κ Tr r dp p D j * siTemperature n M κ Tr r dp p D j) :=
    sum_nonneg fun j hj => mul_nonneg (hw j (mem_range.1 hj)) (mul_self_nonneg _)
  have := mul_self_nonneg (siPressure n M pr r dp D)
  positivity

/-- `B` of a difference is the difference of the values. -/
theorem siOperator_sub (D E : ℕ → ℝ) (k : ℕ) :
    siOperator n M R κ Tr pr r dp p (fun j => D j - E j) k
      = siOperator n M R κ Tr pr r dp p D k - siOperator n M R κ Tr pr r dp p E k := by
  have a (k : ℕ) : integralAbove n M (fun j => (D j - E j) * dp j * r j) k
      = integralAbove n M (fun j => D j * dp j * r j) k
        - integralAbove n M (fun j => E j * dp j * r j) k := by
    simp only [integralAbove, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have b (X Y : ℕ → ℝ) (k : ℕ) :
      integralBelow n M (fun j => R * (X j - Y j) * (dp j / p j) * r j) k
      = integralBelow n M (fun j => R * X j * (dp j / p j) * r j) k
        - integralBelow n M (fun j => R * Y j * (dp j / p j) * r j) k := by
    simp only [integralBelow, integralAbove, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have t : siTemperature n M κ Tr r dp p (fun j => D j - E j) = fun j =>
      siTemperature n M κ Tr r dp p D j - siTemperature n M κ Tr r dp p E j := by
    funext j
    simp only [siTemperature, a]
    ring
  simp only [siOperator, siGeopotential, t, b, siPressure, a]
  ring

/-- **The semi-implicit system has at most one solution** for every `c ≤ 0`, if the weights are
positive and the weighted form of `B` is not negative. No eigenvalues are needed. -/
theorem siSystem_injective {c : ℝ} (hc : c ≤ 0) (hw : ∀ j < n, 0 < layerWeight n M r dp j)
    (hB : ∀ D : ℕ → ℝ,
      0 ≤ ∑ k ∈ range n, layerWeight n M r dp k * D k * siOperator n M R κ Tr pr r dp p D k)
    {D E : ℕ → ℝ}
    (h : ∀ k < n, D k - c * siOperator n M R κ Tr pr r dp p D k
      = E k - c * siOperator n M R κ Tr pr r dp p E k) :
    ∀ k < n, D k = E k := by
  let F : ℕ → ℝ := fun j => D j - E j
  have hF : ∀ k < n, F k = c * siOperator n M R κ Tr pr r dp p F k := by
    intro k hk
    have := h k hk
    simp only [F, siOperator_sub]
    linarith
  have hs : ∑ k ∈ range n, layerWeight n M r dp k * F k ^ 2
      = c * ∑ k ∈ range n, layerWeight n M r dp k * F k * siOperator n M R κ Tr pr r dp p F k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    linear_combination layerWeight n M r dp k * F k * hF k (mem_range.1 hk)
  have h0 : ∑ k ∈ range n, layerWeight n M r dp k * F k ^ 2 = 0 :=
    le_antisymm (hs ▸ mul_nonpos_of_nonpos_of_nonneg hc (hB F))
      (sum_nonneg fun k hk => mul_nonneg (hw k (mem_range.1 hk)).le (sq_nonneg _))
  intro k hk
  have := (sum_eq_zero_iff_of_nonneg fun k hk =>
    mul_nonneg (hw k (mem_range.1 hk)).le (sq_nonneg (F k))).1 h0 k (mem_range.2 hk)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 this).resolve_left (hw k hk).ne'))

/-- `SIB` as a matrix: column `j` is the response to a divergence of 1 in layer `j`. -/
def siMatrix {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (R κ Tr pr : K) (r dp p : ℕ → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j => siOperator n M R κ Tr pr r dp p (fun i => if i = j then 1 else 0) k

/-- `siMatrix` applies `B`, so `B` is linear and depends only on the `n` layers. `D` may have any values
outside them. -/
theorem siMatrix_mulVec {K : Type*} [Field K] {M : ℕ → ℕ → K} {R κ Tr pr : K} {r dp p : ℕ → K}
    (D : ℕ → K) (k : Fin n) :
    (siMatrix n M R κ Tr pr r dp p).mulVec (fun j => D j) k = siOperator n M R κ Tr pr r dp p D k := by
  have a (k : ℕ) : integralAbove n M (fun j => D j * dp j * r j) k
      = ∑ i : Fin n, integralAbove n M (fun j => (if j = i then 1 else 0) * dp j * r j) k * D i := by
    simp only [integralAbove, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single ⟨j, mem_range.1 hj⟩
      (fun i _ hi => by rw [ite_eq_right fun e => hi (Fin.ext e.symm)]; ring) (by simp)]
    simp
    ring
  have t (j : ℕ) : siTemperature n M κ Tr r dp p D j = ∑ i : Fin n,
      siTemperature n M κ Tr r dp p (fun j => if j = i then 1 else 0) j * D i := by
    simp only [siTemperature, a j, mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have b (k : ℕ) : integralAbove n M (fun j => R * siTemperature n M κ Tr r dp p D j * (dp j / p j)
        * r j) k = ∑ i : Fin n, integralAbove n M (fun j => R * siTemperature n M κ Tr r dp p
          (fun j => if j = i then 1 else 0) j * (dp j / p j) * r j) k * D i := by
    simp only [integralAbove, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [t j]
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp only [Matrix.mulVec, dotProduct, siMatrix, Matrix.of_apply, siOperator, siGeopotential,
    integralBelow, b, siPressure, a n, sum_div, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The matrix of the semi-implicit system is invertible** for every `c ≤ 0`, under the same
conditions. So the system has exactly one solution. -/
theorem isUnit_siSystem {c : ℝ} (hc : c ≤ 0) (hw : ∀ j < n, 0 < layerWeight n M r dp j)
    (hB : ∀ D : ℕ → ℝ,
      0 ≤ ∑ k ∈ range n, layerWeight n M r dp k * D k * siOperator n M R κ Tr pr r dp p D k) :
    IsUnit (1 - c • siMatrix n M R κ Tr pr r dp p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro D E h
  let ext (v : Fin n → ℝ) (j : ℕ) : ℝ := if hj : j < n then v ⟨j, hj⟩ else 0
  have hv (v : Fin n → ℝ) : v = fun j : Fin n => ext v j := by
    funext j
    simp [ext]
  have hm (v : Fin n → ℝ) (k : Fin n) : (1 - c • siMatrix n M R κ Tr pr r dp p).mulVec v k
      = ext v k - c * siOperator n M R κ Tr pr r dp p (ext v) k := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ← siMatrix_mulVec (ext v) k, ← hv v, ← congrFun (hv v) k]
  have key := siSystem_injective hc hw hB (D := ext D) (E := ext E) fun k hk => by
    have := congrFun h ⟨k, hk⟩
    rwa [hm, hm] at this
  rw [hv D, hv E]
  funext j
  exact key j j.2

end Bjerknes.Dynamics

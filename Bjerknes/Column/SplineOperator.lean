module

public import Bjerknes.Column.OperatorExactness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The finite-element integral as a matrix, for any number of layers

`SUVERTFEB` (`arpifs/setup/`, CY48R1.1) builds the integral operator as a product of four matrices:
evaluation of the output basis, inverse of the mass matrix, load matrix, inverse of the fit matrix.
This file writes that product for any continuous basis functions, with the default settings listed in
`Bjerknes.Column.TwoLevels`. Functions are on the whole line; a spline is continued beyond the column
by its end polynomials.

* `operatorMatrix_mulVec`: if the two inverted matrices are invertible, the product fits the data,
  integrates the fit from the top, projects the integral and evaluates the result. This links the
  matrix to `IsProjection`, which `Bjerknes.Column.OperatorExactness` is about.
* `isUnit_det_massMatrix`: the mass matrix is invertible when the output basis is linearly independent
  on the column.
* `operatorMatrix_const`: constant data are integrated exactly, if both matrices are invertible, the
  input functions span the constants and the output functions span `η`.
* `operatorMatrix_eq_of_span_eq`: for the same data and output points, another basis of the same spaces
  gives the same matrix. So B-splines can be replaced by functions that are easier to handle.

Which spaces OpenIFS uses, and whether its fit matrix is invertible, is not part of this file. The
program inverts both matrices in floating point.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset Matrix intervalIntegral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The function with coefficients `c` in the basis `φ`. -/
def combination (φ : ι → ℝ → ℝ) (c : ι → ℝ) (s : ℝ) : ℝ := ∑ i, c i * φ i s

/-- Fit matrix (`SETGP2VFE`): the data functionals `l` applied to the input basis. A functional is the
value at a level, or the slope at the top or at the surface. -/
def fitMatrix (l : ι → (ℝ → ℝ) → ℝ) (φ : ι → ℝ → ℝ) : Matrix ι ι ℝ := .of fun i j => l i (φ j)

/-- Mass matrix (`SUVFE_MATRIX`, `KTYPE = 0`) of the output basis. -/
noncomputable def massMatrix (ψ : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  .of fun i j => ∫ s in (0 : ℝ)..1, ψ i s * ψ j s

/-- Load matrix (`SUVFE_MATRIX`, `KTYPE = -1`): integrals of the input basis from the top, tested with
the output basis. -/
noncomputable def loadMatrix (φ ψ : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  .of fun i j => ∫ s in (0 : ℝ)..1, ψ i s * ∫ t in (0 : ℝ)..s, φ j t

/-- Values of the output basis at the points `p`. -/
def evalMatrix (ψ : ι → ℝ → ℝ) (p : κ → ℝ) : Matrix κ ι ℝ := .of fun k i => ψ i (p k)

/-- `POPER` in `SUVERTFEB`. -/
noncomputable def operatorMatrix (l : ι → (ℝ → ℝ) → ℝ) (φ ψ : ι → ℝ → ℝ) (p : κ → ℝ) :
    Matrix κ ι ℝ :=
  evalMatrix ψ p * ((massMatrix ψ)⁻¹ * (loadMatrix φ ψ * (fitMatrix l φ)⁻¹))

/-- Coefficients of the fitted function. -/
noncomputable def fitCoefficients (l : ι → (ℝ → ℝ) → ℝ) (φ : ι → ℝ → ℝ) (x : ι → ℝ) : ι → ℝ :=
  (fitMatrix l φ)⁻¹ *ᵥ x

/-- Coefficients of the projected integral. -/
noncomputable def projectionCoefficients (l : ι → (ℝ → ℝ) → ℝ) (φ ψ : ι → ℝ → ℝ) (x : ι → ℝ) :
    ι → ℝ :=
  (massMatrix ψ)⁻¹ *ᵥ (loadMatrix φ ψ *ᵥ fitCoefficients l φ x)

variable {l : ι → (ℝ → ℝ) → ℝ} {φ ψ : ι → ℝ → ℝ} {p : κ → ℝ}

omit [DecidableEq ι] in
theorem continuous_combination (hφ : ∀ i, Continuous (φ i)) (c : ι → ℝ) :
    Continuous (combination φ c) := by
  unfold combination
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- Every function in the span of continuous functions is continuous. -/
theorem span_continuous (hψ : ∀ i, Continuous (ψ i)) {w : ℝ → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range ψ)) : Continuous w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact hψ i
  | zero => exact continuous_const
  | add u v _ _ iu iv => exact iu.add iv
  | smul a u _ iu => exact iu.const_smul a

omit [DecidableEq ι] in
/-- The integral of a combination is the combination of the integrals. -/
theorem integral_combination (hφ : ∀ i, Continuous (φ i)) (c : ι → ℝ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, combination φ c t = ∑ i, c i * ∫ t in (0 : ℝ)..s, φ i t := by
  unfold combination
  rw [integral_finsetSum fun i _ => ((hφ i).const_mul (c i)).intervalIntegrable _ _]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

/-- **The mass matrix is invertible** when no combination of the output basis vanishes on the whole
column, other than the one with coefficients zero. -/
theorem isUnit_det_massMatrix (hψ : ∀ i, Continuous (ψ i))
    (h : ∀ c, (∀ s ∈ Set.Icc (0 : ℝ) 1, combination ψ c s = 0) → c = 0) :
    IsUnit (massMatrix ψ).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (massMatrix ψ).mulVecLin).2 fun c hc => h c ?_
  have hsq : ∫ s in (0 : ℝ)..1, combination ψ c s ^ 2 = 0 := by
    have e : ∀ s, combination ψ c s ^ 2 = ∑ i, ∑ j, c i * (ψ i s * ψ j s * c j) := by
      intro s
      rw [sq, combination, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have c1 (i j : ι) : Continuous fun s => c i * (ψ i s * ψ j s * c j) := by fun_prop
    simp only [e]
    rw [integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => c1 i j).intervalIntegrable _ _]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum fun j _ => (c1 i j).intervalIntegrable _ _]
    simp only [integral_const_mul, integral_mul_const, ← mul_sum]
    have hi : (massMatrix ψ *ᵥ c) i = 0 := congrFun hc i
    simp only [mulVec, dotProduct, massMatrix, of_apply] at hi
    rw [hi, mul_zero]
  have hcont := (continuous_combination hψ c).pow 2
  intro s hs
  by_contra hne
  exact (intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun _ _ => sq_nonneg _)
    ⟨s, hs, (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hne)⟩).ne' hsq

/-- **The matrix product fits, integrates, projects and evaluates.** For data `x`, the function `f`
below has the data `x`; `g` is the projection of its integral onto the span of the output basis; and
the matrix returns the values of `g`. -/
theorem operatorMatrix_mulVec (hl : ∀ i c, l i (combination φ c) = ∑ j, c j * l i (φ j))
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ i, Continuous (ψ i)) (hG : IsUnit (fitMatrix l φ).det)
    (hA : IsUnit (massMatrix ψ).det) (x : ι → ℝ) :
    let f := combination φ (fitCoefficients l φ x)
    let g := combination ψ (projectionCoefficients l φ ψ x)
    (∀ i, l i f = x i) ∧ IsProjection (Submodule.span ℝ (Set.range ψ)) f g ∧
      ∀ k, (operatorMatrix l φ ψ p *ᵥ x) k = g (p k) := by
  intro f g
  refine ⟨fun i => ?_, ⟨?_, ?_⟩, fun k => ?_⟩
  · have h : fitMatrix l φ *ᵥ fitCoefficients l φ x = x := by
      rw [fitCoefficients, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
    rw [hl, ← congrFun h i]
    simp only [mulVec, dotProduct, fitMatrix, of_apply, mul_comm]
  · have : g = ∑ i, projectionCoefficients l φ ψ x i • ψ i := by
      funext s
      simp [g, combination]
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hf := continuous_combination hφ (fitCoefficients l φ x)
    have hg := continuous_combination hψ (projectionCoefficients l φ ψ x)
    have hF : Continuous fun s => ∫ t in (0 : ℝ)..s, f t :=
      intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) 0
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have h : massMatrix ψ *ᵥ projectionCoefficients l φ ψ x
          = loadMatrix φ ψ *ᵥ fitCoefficients l φ x := by
        rw [projectionCoefficients, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
      have hi := congrFun h i
      simp only [mulVec, dotProduct, massMatrix, loadMatrix, of_apply, ← integral_mul_const] at hi
      have hP (j : ι) : Continuous fun s => ∫ t in (0 : ℝ)..s, φ j t :=
        intervalIntegral.continuous_primitive (fun _ _ => (hφ j).intervalIntegrable _ _) 0
      have c1 (j : ι) : Continuous fun s => ψ i s * ψ j s * projectionCoefficients l φ ψ x j := by
        fun_prop
      have c2 (j : ι) : Continuous fun s =>
          (ψ i s * ∫ t in (0 : ℝ)..s, φ j t) * fitCoefficients l φ x j :=
        ((hψ i).mul (hP j)).mul continuous_const
      have e : ∀ s, (g s - ∫ t in (0 : ℝ)..s, f t) * ψ i s
          = (∑ j, ψ i s * ψ j s * projectionCoefficients l φ ψ x j)
            - ∑ j, (ψ i s * ∫ t in (0 : ℝ)..s, φ j t) * fitCoefficients l φ x j := by
        intro s
        rw [integral_combination hφ, sub_mul, sum_mul]
        simp only [g, combination, sum_mul]
        congr 1 <;> exact sum_congr rfl fun j _ => by ring
      simp only [e]
      rw [integral_sub ((continuous_finsetSum _ fun j _ => c1 j).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun j _ => c2 j).intervalIntegrable _ _),
        integral_finsetSum fun j _ => (c1 j).intervalIntegrable _ _,
        integral_finsetSum fun j _ => (c2 j).intervalIntegrable _ _, hi, sub_self]
    | zero => simp
    | add u v hu hv iu iv =>
      have cu : Continuous fun s => (g s - ∫ t in (0 : ℝ)..s, f t) * u s :=
        (hg.sub hF).mul (span_continuous hψ hu)
      have cv : Continuous fun s => (g s - ∫ t in (0 : ℝ)..s, f t) * v s :=
        (hg.sub hF).mul (span_continuous hψ hv)
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _), iu, iv, add_zero]
    | smul a u _ iu =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul, iu, mul_zero]
  · simp only [operatorMatrix, ← mulVec_mulVec]
    simp only [g, combination, projectionCoefficients, fitCoefficients, mulVec, dotProduct, evalMatrix,
      of_apply, mul_comm]

/-- **Constant data.** If the input basis contains the constants and the output basis contains `η`, the
matrix turns the data of the constant `a` into `a` times the coordinate `p k`, exactly. -/
theorem operatorMatrix_const (hl : ∀ i c, l i (combination φ c) = ∑ j, c j * l i (φ j))
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ i, Continuous (ψ i)) (hG : IsUnit (fitMatrix l φ).det)
    (hA : IsUnit (massMatrix ψ).det) {c₁ : ι → ℝ} (h1 : combination φ c₁ = fun _ => 1)
    (hid : (fun s => s) ∈ Submodule.span ℝ (Set.range ψ)) (a : ℝ) {k : κ}
    (hp : p k ∈ Set.Icc (0 : ℝ) 1) :
    (operatorMatrix l φ ψ p *ᵥ fun i => a * l i fun _ => 1) k = a * p k := by
  obtain ⟨-, hproj, hval⟩ :=
    operatorMatrix_mulVec (p := p) hl hφ hψ hG hA fun i => a * l i fun _ => 1
  have hc : fitCoefficients l φ (fun i => a * l i fun _ => 1) = a • c₁ := by
    have : (fun i => a * l i fun _ => 1) = fitMatrix l φ *ᵥ (a • c₁) := by
      funext i
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← h1, hl]
      simp only [mulVec, dotProduct, fitMatrix, of_apply, mul_comm]
    rw [fitCoefficients, this, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  have hf : combination φ (a • c₁) = fun _ => a := by
    funext s
    have := congrFun h1 s
    simp only [combination, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at this ⊢
    rw [this, mul_one]
  rw [hc, hf] at hproj
  rw [hval k]
  have := hproj.eq_of_mem (G := fun s => a * s) (fun w hw => span_continuous hψ hw)
    (Submodule.smul_mem _ a hid) (fun s _ => by simp [mul_comm]) _ hp
  rw [this]
  simp [mul_comm]

omit [DecidableEq ι] in
/-- The fit matrix in another basis. -/
theorem fitMatrix_changeBasis (hl : ∀ i c, l i (combination φ c) = ∑ j, c j * l i (φ j))
    (P : ι → ι → ℝ) :
    fitMatrix l (fun i => combination φ (P i)) = fitMatrix l φ * (of P)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [fitMatrix, of_apply, hl, transpose_apply, mul_comm]

omit [DecidableEq ι] in
/-- The mass matrix in another basis. -/
theorem massMatrix_changeBasis (hψ : ∀ i, Continuous (ψ i)) (Q : ι → ι → ℝ) :
    massMatrix (fun i => combination ψ (Q i)) = of Q * massMatrix ψ * (of Q)ᵀ := by
  ext i j
  have c1 (a b : ι) : Continuous fun s => Q i b * (ψ b s * ψ a s) * Q j a := by fun_prop
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, massMatrix, of_apply, transpose_apply, sum_mul, ← integral_const_mul,
    ← integral_mul_const]
  rw [sum_congr rfl fun a _ =>
      (integral_finsetSum fun b _ => (c1 a b).intervalIntegrable _ _).symm,
    ← integral_finsetSum fun a _ =>
      (continuous_finsetSum _ fun b _ => c1 a b).intervalIntegrable _ _]
  refine integral_congr fun s _ => ?_
  simp only [combination, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- A change of basis by invertible matrices `P`, `Q` does not change the operator. -/
theorem operatorMatrix_changeBasis (hl : ∀ i c, l i (combination φ c) = ∑ j, c j * l i (φ j))
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ i, Continuous (ψ i)) {P Q : ι → ι → ℝ}
    (hP : IsUnit (of P).det) (hQ : IsUnit (of Q).det) :
    operatorMatrix l (fun i => combination φ (P i)) (fun i => combination ψ (Q i)) p
      = operatorMatrix l φ ψ p := by
  have hPt : IsUnit (of P)ᵀ.det := by rwa [det_transpose]
  have hQt : IsUnit (of Q)ᵀ.det := by rwa [det_transpose]
  have e2 : evalMatrix (fun i => combination ψ (Q i)) p = evalMatrix ψ p * (of Q)ᵀ := by
    ext k i
    rw [Matrix.mul_apply]
    simp only [evalMatrix, of_apply, combination, transpose_apply, mul_comm]
  have hI (j : ι) : Continuous fun s => ∫ t in (0 : ℝ)..s, φ j t :=
    intervalIntegral.continuous_primitive (fun _ _ => (hφ j).intervalIntegrable _ _) 0
  have e4 : loadMatrix (fun i => combination φ (P i)) (fun i => combination ψ (Q i))
      = of Q * loadMatrix φ ψ * (of P)ᵀ := by
    ext i j
    have c1 (a b : ι) : Continuous fun s => Q i b * (ψ b s * ∫ t in (0 : ℝ)..s, φ a t) * P j a :=
      (continuous_const.mul ((hψ b).mul (hI a))).mul continuous_const
    have h (a b : ι) : Q i b * (∫ s in (0 : ℝ)..1, ψ b s * ∫ t in (0 : ℝ)..s, φ a t) * P j a
        = ∫ s in (0 : ℝ)..1, Q i b * (ψ b s * ∫ t in (0 : ℝ)..s, φ a t) * P j a := by
      rw [integral_mul_const, integral_const_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, loadMatrix, of_apply, transpose_apply, sum_mul, h]
    rw [sum_congr rfl fun a _ =>
        (integral_finsetSum fun b _ => (c1 a b).intervalIntegrable _ _).symm,
      ← integral_finsetSum fun a _ =>
        (continuous_finsetSum _ fun b _ => c1 a b).intervalIntegrable _ _]
    refine integral_congr fun s _ => ?_
    simp only [integral_combination hφ]
    simp only [combination, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [operatorMatrix, fitMatrix_changeBasis hl P, e2, massMatrix_changeBasis hψ Q, e4, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ hQ, mul_nonsing_inv_cancel_left _ _ hQt,
    mul_nonsing_inv_cancel_left _ _ hPt]

omit [DecidableEq ι] in
/-- Independence, stated with `combination`. -/
theorem linearIndependent_of_combination (h : ∀ c : ι → ℝ, combination φ c = 0 → c = 0) :
    LinearIndependent ℝ φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  refine congrFun (h g ?_) i
  rw [← hg]
  funext s
  simp [combination]

/-- Two bases of the same space differ by an invertible matrix. -/
theorem exists_changeBasis {φ' : ι → ℝ → ℝ} (h : LinearIndependent ℝ φ)
    (hs : Submodule.span ℝ (Set.range φ) = Submodule.span ℝ (Set.range φ')) :
    ∃ P : ι → ι → ℝ, IsUnit (of P).det ∧ φ' = fun i => combination φ (P i) := by
  have hm : ∀ i, ∃ c : ι → ℝ, ∑ j, c j • φ j = φ' i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hm' : ∀ i, ∃ c : ι → ℝ, ∑ j, c j • φ' j = φ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hm
  choose R hR using hm'
  refine ⟨P, ?_, ?_⟩
  · have h1 : of R * of P = 1 := by
      ext i k
      have e : ∑ k, (of R * of P) i k • φ k = ∑ k, (1 : Matrix ι ι ℝ) i k • φ k := by
        simp only [Matrix.mul_apply, of_apply, sum_smul, mul_smul, Matrix.one_apply, ite_smul,
          one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
        rw [sum_comm]
        simp only [← smul_sum, hP, hR]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 h
        (fun k => (of R * of P) i k - (1 : Matrix ι ι ℝ) i k)
        (by simp only [sub_smul, sum_sub_distrib, e, sub_self]) k)
    exact (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ h1)
  · funext i s
    rw [← hP i]
    simp [combination]

/-- **The matrix depends on the basis functions only through the spaces they span.** -/
theorem operatorMatrix_eq_of_span_eq {φ' ψ' : ι → ℝ → ℝ}
    (hl : ∀ i c, l i (combination φ c) = ∑ j, c j * l i (φ j))
    (hφ : ∀ i, Continuous (φ i)) (hψ : ∀ i, Continuous (ψ i)) (iφ : LinearIndependent ℝ φ)
    (iψ : LinearIndependent ℝ ψ)
    (sφ : Submodule.span ℝ (Set.range φ) = Submodule.span ℝ (Set.range φ'))
    (sψ : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range ψ')) :
    operatorMatrix l φ' ψ' p = operatorMatrix l φ ψ p := by
  obtain ⟨P, hP, rfl⟩ := exists_changeBasis iφ sφ
  obtain ⟨Q, hQ, rfl⟩ := exists_changeBasis iψ sψ
  exact operatorMatrix_changeBasis hl hφ hψ hP hQ

end Bjerknes.Column

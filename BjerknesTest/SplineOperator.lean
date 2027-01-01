module

import Bjerknes.Column.SplineOperator

/-!
# Example: the smallest finite-element integral

One layer with its level at 1/2, a constant as input basis and `η` as output basis, evaluated at the
level and at the surface.
-/

open Bjerknes.Column Matrix

namespace BjerknesTest.SplineOperator

noncomputable def value (_ : Fin 1) (f : ℝ → ℝ) : ℝ := f (1 / 2)
def one (_ : Fin 1) (_ : ℝ) : ℝ := 1
def eta (_ : Fin 1) (s : ℝ) : ℝ := s
noncomputable def point : Fin 2 → ℝ := ![1 / 2, 1]

theorem value_combination (i : Fin 1) (c : Fin 1 → ℝ) :
    value i (combination one c) = ∑ j, c j * value i (one j) := rfl

theorem isUnit_fit : IsUnit (fitMatrix value one).det := by
  simp [fitMatrix, value, one]

theorem isUnit_mass : IsUnit (massMatrix eta).det := by
  refine isUnit_det_massMatrix (fun _ => by unfold eta; fun_prop) fun c h => ?_
  funext i
  have := h 1 (by norm_num)
  rw [Subsingleton.elim i 0]
  simpa [combination, eta] using this

/-- All hypotheses of `operatorMatrix_mulVec` are met. -/
example (x : Fin 1 → ℝ) :=
  operatorMatrix_mulVec (p := point) value_combination (fun _ => by unfold one; fun_prop)
    (fun _ => by unfold eta; fun_prop) isUnit_fit isUnit_mass x

/-- The constant 3 has the integral 3/2 down to the level and 3 down to the surface. -/
example : (operatorMatrix value one eta point *ᵥ fun _ => 3) 0 = 3 / 2 ∧
    (operatorMatrix value one eta point *ᵥ fun _ => 3) 1 = 3 := by
  have h (k : Fin 2) (hk : point k ∈ Set.Icc (0 : ℝ) 1) :=
    operatorMatrix_const (p := point) value_combination (fun _ => by unfold one; fun_prop)
      (fun _ => by unfold eta; fun_prop) isUnit_fit isUnit_mass (c₁ := 1)
      (by funext s; simp [combination, one]) (Submodule.subset_span ⟨0, rfl⟩) 3 hk
  have h0 := h 0 (by norm_num [point])
  have h1 := h 1 (by norm_num [point])
  simp only [value, mul_one] at h0 h1
  exact ⟨h0.trans (by norm_num [point]), h1.trans (by norm_num [point])⟩

/-- Twice the basis functions span the same spaces and give the same matrix. -/
example : operatorMatrix value (fun i s => 2 * one i s) (fun i s => 2 * eta i s) point
    = operatorMatrix value one eta point := by
  have ind {f : Fin 1 → ℝ → ℝ} (h : f 0 1 ≠ 0) : LinearIndependent ℝ f :=
    Fintype.linearIndependent_iff.2 fun c hc i => by
      have := congrFun hc 1
      rw [Subsingleton.elim i 0]
      simpa [h] using this
  have span (f : Fin 1 → ℝ → ℝ) : Submodule.span ℝ (Set.range f)
      = Submodule.span ℝ (Set.range fun i s => 2 * f i s) := by
    have : (fun i s => 2 * f i s) = (2 : ℝ) • f := by
      funext i s
      simp
    rw [this, Set.range_unique, Set.range_unique]
    exact (Submodule.span_singleton_smul_eq (by norm_num) _).symm
  exact operatorMatrix_eq_of_span_eq value_combination (fun _ => by unfold one; fun_prop)
    (fun _ => by unfold eta; fun_prop) (ind (by norm_num [one])) (ind (by norm_num [eta])) (span _)
    (span _)

end BjerknesTest.SplineOperator

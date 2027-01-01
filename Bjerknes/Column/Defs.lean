module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# One column of air: discrete definitions

The formulas of `GPHPRE` and `GPGEO` in OpenIFS (`ifs-source/arpifs/adiab/`, CY48R1.1), on the
finite-difference branch with the logarithmic `delta` (`LVERTFE = .FALSE.`, `NDLNPR = 0`).

## Conventions

* SI units: pressure in Pa, temperature in K, geopotential in J/kg, gas constant in J/(kg K).
* A column has `n` layers. **Half level** `k`, for `k ≤ n`, is `JLEV = k` in Fortran: `0` is the
  top and `n` is the surface.
* **Layer** `i`, for `i < n`, lies between half levels `i` and `i + 1`. It is `JLEV = i + 1` in
  Fortran, whose layers start at 1. This is the only shift between the two numberings.
* Quantities are functions on `ℕ`. Values outside the ranges above have no meaning.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Pressure at half level `k` (`PRESH`), from the hybrid coefficients and surface pressure. -/
def halfPressure {K : Type*} [Field K] (A B : ℕ → K) (ps : K) (k : ℕ) : K := A k + B k * ps

/-- Difference of a half-level quantity across layer `i`, lower minus upper. Applied to pressure
it is `DELP`; applied to `B` it is `VDELB`. -/
def diff {K : Type*} [Field K] (x : ℕ → K) (i : ℕ) : K := x (i + 1) - x i

/-- Whether layer `i` gets the special treatment of the top layer: it is the first layer, and the
pressure above it is at most `toppres` (`TOPPRES`, 0.1 Pa).

Fortran decides this once per call: one such column makes the top layer special in every column of
the batch. The two rules agree when `B 0 = 0`, because all columns then have the same `p 0`. -/
def IsSpecialTop (toppres : ℝ) (p : ℕ → ℝ) (i : ℕ) : Prop := i = 0 ∧ p 0 ≤ toppres

open Classical in
/-- `delta` (`LNPR`): the logarithm of the pressure ratio across layer `i`. -/
noncomputable def delta (toppres : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  if IsSpecialTop toppres p i then Real.log (p 1 / toppres) else Real.log (p (i + 1) / p i)

open Classical in
/-- `alpha` (`ALPH`). In the special top layer it is the parameter `alphaTop` (`RHYDR0`). -/
noncomputable def alpha (toppres alphaTop : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  if IsSpecialTop toppres p i then alphaTop else 1 - p i / diff p i * delta toppres p i

open Classical in
/-- `rtgr` (`RTGR`): the gradient of pressure over pressure in layer `i` is `rtgr` times the
gradient of surface pressure. -/
noncomputable def rtgr (toppres : ℝ) (A B : ℕ → ℝ) (ps : ℝ) (i : ℕ) : ℝ :=
  let p := halfPressure A B ps
  if IsSpecialTop toppres p i then diff B i / diff p i
  else (diff B i + (A (i + 1) * B i - A i * B (i + 1)) * delta toppres p i / diff p i) / diff p i

/-- Geopotential at half level `k ≤ n` (`PHI`): surface value plus the thickness of every layer
below. The gas constant is `R` and `T i` is the temperature of layer `i`. -/
def halfGeopotential {K : Type*} [Field K] (n : ℕ) (R phis : K) (T δ : ℕ → K) (k : ℕ) : K :=
  phis + ∑ j ∈ Ico k n, R * T j * δ j

/-- Geopotential of layer `i < n` (`PHIF`). -/
noncomputable def layerGeopotential (n : ℕ) (R phis : ℝ) (T δ α : ℕ → ℝ) (i : ℕ) : ℝ :=
  halfGeopotential n R phis T δ (i + 1) + α i * (R * T i)

/-- Pressure of layer `i` (`PRESF`) when `LAPRXPK` is true. -/
noncomputable def meanPressure (p : ℕ → ℝ) (i : ℕ) : ℝ := (p i + p (i + 1)) / 2

/-- Pressure of layer `i` (`PRESF`) when `LAPRXPK` is false. -/
noncomputable def alphaPressure (p α : ℕ → ℝ) (i : ℕ) : ℝ := Real.exp (-α i) * p (i + 1)

section Recursion

variable {n : ℕ} {R phis : ℝ} {T δ : ℕ → ℝ}

@[simp] theorem halfGeopotential_surface : halfGeopotential n R phis T δ n = phis := by
  simp [halfGeopotential]

/-- The upward recursion that `GPGEO` uses. -/
theorem halfGeopotential_eq_add {i : ℕ} (hi : i < n) :
    halfGeopotential n R phis T δ i = halfGeopotential n R phis T δ (i + 1) + R * T i * δ i := by
  rw [halfGeopotential, halfGeopotential, sum_eq_sum_Ico_succ_bot hi]
  ring

/-- Adding a layer at the bottom raises the surface seen by the layers above. -/
theorem halfGeopotential_succ {k : ℕ} (hk : k ≤ n) :
    halfGeopotential (n + 1) R phis T δ k
      = halfGeopotential n R (phis + R * T n * δ n) T δ k := by
  rw [halfGeopotential, halfGeopotential, sum_Ico_succ_top hk]
  ring

end Recursion

theorem delta_of_not_special {toppres : ℝ} {p : ℕ → ℝ} {i : ℕ}
    (h : ¬ IsSpecialTop toppres p i) : delta toppres p i = Real.log (p (i + 1) / p i) :=
  ite_eq_right h

theorem alpha_of_special {toppres alphaTop : ℝ} {p : ℕ → ℝ} {i : ℕ}
    (h : IsSpecialTop toppres p i) : alpha toppres alphaTop p i = alphaTop :=
  ite_eq_left h

/-- Outside the special top layer, `alpha` satisfies the relation behind D5 and D6. -/
theorem alpha_mul_diff {toppres alphaTop : ℝ} {p : ℕ → ℝ} {i : ℕ}
    (h : ¬ IsSpecialTop toppres p i) (hp : diff p i ≠ 0) :
    alpha toppres alphaTop p i * diff p i = diff p i - p i * delta toppres p i := by
  rw [alpha, ite_eq_right h]
  field_simp

end Bjerknes.Column

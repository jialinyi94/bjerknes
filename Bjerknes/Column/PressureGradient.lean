module

public import Bjerknes.Column.LayerCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pressure gradient force with an integral operator

The finite-element, hydrostatic branches of `GPGRXYB`, `GPGRGEO` and `GPGRP` (`arpifs/adiab/`,
CY48R1.1). They take the horizontal gradients of surface pressure, temperature and surface
geopotential and return the gradient of geopotential along a model level, and the pressure gradient
force.

* `hasDerivAt_surfacePressure`: `GP_SPV` returns surface pressure and its exact gradient from the
  logarithm of surface pressure, which is the spectral variable.
* `hasDerivAt_levelDelta`: `GPGRXYB` returns the exact derivative of `LNPR`.
* `hasDerivAt_operatorGeopotential`: `GPGRGEO` returns the exact derivative of the discrete
  geopotential that `GPGEO` computes, for any integral matrix, so it adds no error beyond that of the
  discrete geopotential. `hasDerivAt_halfGeopotential` is the same at half levels.
* `pressureGradient_eq`: `GPGRP` returns the gradient of geopotential plus `R T` times the gradient
  of the logarithm of pressure, both along the level. The two terms need not cancel for air at rest
  over a slope.

By default (`LGRADSP`) the caller of `GPGRP` then subtracts a correction from the spectral filter of
the previous step, which is not modelled here, so the force in the wind equation is not exactly minus
`pressureGradient`. The non-hydrostatic terms are left out.

The program passes the product `R T` and its gradient. By default (`LSPRT`) these are `RD` times
virtual temperature and its gradient, so `R` is `RD` and `T` the virtual temperature (see
`Bjerknes.Column.MoistAir`).

`x` is distance in one horizontal direction and `psx` the derivative of surface pressure. `dA`, `dB`
are `VDELA`, `VDELB`; `A`, `B` are `VAF`, `VBF`. The theorems hold for any `A`, `B`; in the program
they are `integralOfDiff` of `dA`, `dB` (see `integral_thickness`).
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Surface pressure from its logarithm (`GP_SPV`). The fields of the previous time step, which
`GP_SPV` does not compute by default, are left out. -/
noncomputable def surfacePressure (l : ℝ) : ℝ := Real.exp l

/-- `COEFD` in `GPGRXYB`; times the gradient of surface pressure it is the gradient of `LNPR`. -/
def deltaCoefficient {K : Type*} [Field K] (dB B dp p : ℕ → K) (i : ℕ) : K :=
  (dB i * (1 / dp i) - levelRtgr B p i) * levelDelta dp p i

/-- Gradient of geopotential along level `k` (`PHIFL` in `GPGRGEO`). `Tx` is the gradient of
temperature, `δx` that of `LNPR` (`LNPRL`), `phisx` that of surface geopotential. -/
def geopotentialGradient {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (R phisx : K)
    (r T Tx δ δx : ℕ → K) (k : ℕ) : K :=
  phisx + integralBelow n M (fun j => (δ j * (R * Tx j) + δx j * (R * T j)) * r j) k

/-- Gradient of geopotential at half level `k ≤ n` (`PHIHL` in `GPGRGEO`). -/
def halfGeopotentialGradient (n : ℕ) (R phisx : ℝ) (T Tx δ δx : ℕ → ℝ) (k : ℕ) : ℝ :=
  phisx + ∑ j ∈ Ico k n, (δ j * (R * Tx j) + δx j * (R * T j))

/-- Pressure gradient term at level `k` (`PSGRTL` as `GPGRP` returns it). -/
def pressureGradient {K : Type*} [Field K] (R : K) (T B p phix : ℕ → K) (psx : K) (k : ℕ) : K :=
  phix k + R * T k * levelRtgr B p k * psx

variable {n : ℕ} {M : ℕ → ℕ → ℝ} {r A B dA dB : ℕ → ℝ} {ps : ℝ → ℝ} {psx x : ℝ}

/-- `GP_SPV` returns the gradient of the logarithm times surface pressure, which is exact. Surface
pressure is always positive. -/
theorem hasDerivAt_surfacePressure {l : ℝ → ℝ} {lx : ℝ} (h : HasDerivAt l lx x) :
    HasDerivAt (fun y => surfacePressure (l y)) (lx * surfacePressure (l x)) x ∧
      0 < surfacePressure (l x) :=
  ⟨h.exp.congr_deriv (mul_comm _ _), Real.exp_pos _⟩

/-- The derivative of `LNPR = DELP / PRESF` when only surface pressure varies. -/
theorem hasDerivAt_levelDelta (hps : HasDerivAt ps psx x) (i : ℕ)
    (hdp : thickness dA dB (ps x) i ≠ 0) (hp : thickness A B (ps x) i ≠ 0) :
    HasDerivAt (fun y => levelDelta (thickness dA dB (ps y)) (thickness A B (ps y)) i)
      (deltaCoefficient dB B (thickness dA dB (ps x)) (thickness A B (ps x)) i * psx) x := by
  have h1 : HasDerivAt (fun y => thickness dA dB (ps y) i) (dB i * psx) x :=
    (hps.const_mul (dB i)).const_add (dA i)
  have h2 : HasDerivAt (fun y => thickness A B (ps y) i) (B i * psx) x :=
    (hps.const_mul (B i)).const_add (A i)
  refine (h1.div h2 hp).congr_deriv ?_
  simp only [deltaCoefficient, levelRtgr, levelDelta]
  field_simp

/-- **The gradient routine differentiates the discrete geopotential exactly.** -/
theorem hasDerivAt_operatorGeopotential {R phisx : ℝ} {phis : ℝ → ℝ} {T δ : ℕ → ℝ → ℝ}
    {Tx δx : ℕ → ℝ} (hphis : HasDerivAt phis phisx x) (hT : ∀ j < n, HasDerivAt (T j) (Tx j) x)
    (hδ : ∀ j < n, HasDerivAt (δ j) (δx j) x) (k : ℕ) :
    HasDerivAt
      (fun y => operatorGeopotential n M R (phis y) r (fun j => T j y) (fun j => δ j y) k)
      (geopotentialGradient n M R phisx r (fun j => T j x) Tx (fun j => δ j x) δx k) x := by
  have h (l : ℕ) : HasDerivAt
      (fun y => integralAbove n M (fun j => R * T j y * δ j y * r j) l)
      (integralAbove n M (fun j => (δ j x * (R * Tx j) + δx j * (R * T j x)) * r j) l) x := by
    unfold integralAbove
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj := mem_range.mp hj
    convert ((((hT j hj).const_mul R).mul (hδ j hj)).mul_const (r j)).const_mul (M l j) using 1
    ring
  exact hphis.add ((h n).sub (h k))

/-- The same at half levels. -/
theorem hasDerivAt_halfGeopotential {R phisx : ℝ} {phis : ℝ → ℝ} {T δ : ℕ → ℝ → ℝ}
    {Tx δx : ℕ → ℝ} (hphis : HasDerivAt phis phisx x) (hT : ∀ j < n, HasDerivAt (T j) (Tx j) x)
    (hδ : ∀ j < n, HasDerivAt (δ j) (δx j) x) (k : ℕ) :
    HasDerivAt (fun y => halfGeopotential n R (phis y) (fun j => T j y) (fun j => δ j y) k)
      (halfGeopotentialGradient n R phisx (fun j => T j x) Tx (fun j => δ j x) δx k) x := by
  refine hphis.add (HasDerivAt.fun_sum fun j hj => ?_)
  have hj := (mem_Ico.mp hj).2
  exact (((hT j hj).const_mul R).mul (hδ j hj)).congr_deriv (by ring)

/-- The derivative of the logarithm of level pressure when only surface pressure varies. -/
theorem hasDerivAt_log_pressure (hps : HasDerivAt ps psx x) (k : ℕ)
    (hp : thickness A B (ps x) k ≠ 0) :
    HasDerivAt (fun y => Real.log (thickness A B (ps y) k))
      (levelRtgr B (thickness A B (ps x)) k * psx) x := by
  have h : HasDerivAt (fun y => thickness A B (ps y) k) (B k * psx) x :=
    (hps.const_mul (B k)).const_add (A k)
  refine (h.log hp).congr_deriv ?_
  rw [levelRtgr]
  ring

/-- **The pressure gradient term** of the three routines together is `∂φ/∂x + R T ∂(ln p)/∂x` along
the level, with the exact derivatives of the discrete geopotential and of the level pressure. -/
theorem pressureGradient_eq {R phisx : ℝ} {phis : ℝ → ℝ} {T : ℕ → ℝ → ℝ} {Tx : ℕ → ℝ}
    (hps : HasDerivAt ps psx x) (hphis : HasDerivAt phis phisx x)
    (hT : ∀ j < n, HasDerivAt (T j) (Tx j) x) (hdp : ∀ j < n, thickness dA dB (ps x) j ≠ 0)
    (hp : ∀ j < n, thickness A B (ps x) j ≠ 0) {k : ℕ} (hk : k < n) :
    let dp := fun y => thickness dA dB (ps y)
    let p := fun y => thickness A B (ps y)
    let δ := fun y => levelDelta (dp y) (p y)
    pressureGradient R (fun j => T j x) B (p x)
        (geopotentialGradient n M R phisx r (fun j => T j x) Tx (δ x)
          fun j => deltaCoefficient dB B (dp x) (p x) j * psx) psx k
      = deriv (fun y => operatorGeopotential n M R (phis y) r (fun j => T j y) (δ y) k) x
        + R * T k x * deriv (fun y => Real.log (p y k)) x := by
  intro dp p δ
  have h1 := hasDerivAt_operatorGeopotential (M := M) (r := r) (R := R)
    (δ := fun j y => δ y j) hphis hT
    (fun j hj => hasDerivAt_levelDelta hps j (hdp j hj) (hp j hj)) k
  rw [h1.deriv, (hasDerivAt_log_pressure hps k (hp k hk)).deriv, pressureGradient]
  ring

end Bjerknes.Column

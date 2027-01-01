module

public import Bjerknes.Column.VerticalOperator

/-!
# Layer coefficients and pressure with an integral operator

With finite elements the pressure thickness of a layer is `dA i + dB i * ps`, and pressure in the
middle of a layer is the integral of these from the top. Setup first rescales `dA` and `dB`
(`SUVFE_ADJUST_AB` in `arpifs/setup/suvert.F90`, CY48R1.1) so that they integrate to 0 and 1 over the column, as the
continuous coefficients do when pressure at the top is zero. The program does not check that it is:
with another top pressure the thicknesses would still integrate to the full surface pressure.

* `integral_adjustedB`, `integral_adjustedA`: the rescaling achieves this exactly, for any operator
  for which the two integrals used as divisors are not zero.
* `integral_thickness_surface`: so the layer thicknesses integrate to the surface pressure.
* `integral_thickness`: and above each level they integrate to the pressure of that level.

These hold in real arithmetic. `r i` is one over the thickness of layer `i` in `eta`.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Integral from the top to level `k` of a quantity given by its difference across each layer.
Applied to `dA` and `dB` it gives the full-level coefficients `VAF` and `VBF`. -/
def integralOfDiff {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r d : ℕ → K) (k : ℕ) : K :=
  integralAbove n M (fun i => d i * r i) k

/-- `VDELB` after rescaling. -/
def adjustedB {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r dB : ℕ → K) (i : ℕ) : K :=
  dB i / integralOfDiff n M r dB n

/-- The factor that rescales `VDELA` on the default branch (`NVFE_INTBC = 3`). `p₀` is `VP00` and
`dB` is already rescaled. The program first divides `dB` by its integral once more; that integral is
then 1 (`integral_adjustedB`), so the division is left out. So is `VC`, which setup also computes but
this branch never reads. -/
def adjustmentFactor {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r : ℕ → K) (p₀ : K)
    (dA dB : ℕ → K) : K :=
  integralOfDiff n M r (fun i => dA i / p₀ + dB i) n

/-- `VDELA` after rescaling. -/
def adjustedA {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r : ℕ → K) (p₀ : K) (dA dB : ℕ → K)
    (i : ℕ) : K :=
  p₀ * ((dA i / p₀ + dB i) / adjustmentFactor n M r p₀ dA dB - dB i)

/-- Pressure thickness of layer `i` (`DELP`). -/
def thickness {K : Type*} [Field K] (dA dB : ℕ → K) (ps : K) (i : ℕ) : K := dA i + dB i * ps

/-- `LNPR` on the finite-element branch of `GPHPRE`. Here and below `p` is the full-level pressure
(`PRESF`), which is `integralOfDiff` of the thickness, see `integral_thickness`. -/
def levelDelta {K : Type*} [Field K] (dp p : ℕ → K) (i : ℕ) : K := dp i / p i

/-- `RTGR` on the finite-element branch: the gradient of pressure over pressure is this times the
gradient of surface pressure. `B` is `VBF`. -/
def levelRtgr {K : Type*} [Field K] (B p : ℕ → K) (i : ℕ) : K := B i / p i

/-- `ALPH` on the finite-element branch. `ph` is pressure at half levels (`halfPressure`). -/
def levelAlpha {K : Type*} [Field K] (ph p : ℕ → K) (i : ℕ) : K := (ph (i + 1) - p i) / p i

variable {n : ℕ} {M : ℕ → ℕ → ℝ} {r dA dB : ℕ → ℝ} {p₀ ps : ℝ}

theorem integralOfDiff_linear (a b : ℝ) (x y : ℕ → ℝ) (k : ℕ) :
    integralOfDiff n M r (fun i => a * x i + b * y i) k
      = a * integralOfDiff n M r x k + b * integralOfDiff n M r y k := by
  simp only [integralOfDiff, integralAbove, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The rescaled `dB` integrates to 1. -/
theorem integral_adjustedB (h : integralOfDiff n M r dB n ≠ 0) :
    integralOfDiff n M r (adjustedB n M r dB) n = 1 := by
  have := integralOfDiff_linear (n := n) (M := M) (r := r) (integralOfDiff n M r dB n)⁻¹ 0 dB dB n
  simp only [zero_mul, add_zero, inv_mul_cancel₀ h] at this
  rw [← this]
  congr 1
  funext i
  rw [adjustedB, div_eq_inv_mul]

/-- The rescaled `dA` integrates to 0. -/
theorem integral_adjustedA (hB : integralOfDiff n M r dB n = 1)
    (h : adjustmentFactor n M r p₀ dA dB ≠ 0) :
    integralOfDiff n M r (adjustedA n M r p₀ dA dB) n = 0 := by
  have := integralOfDiff_linear (n := n) (M := M) (r := r)
    (p₀ / adjustmentFactor n M r p₀ dA dB) (-p₀) (fun i => dA i / p₀ + dB i) dB n
  rw [hB, ← adjustmentFactor, div_mul_cancel₀ _ h, mul_one, add_neg_cancel] at this
  rw [← this]
  congr 1
  funext i
  rw [adjustedA]
  ring

/-- **Pressure at a level** is the integral of the layer thicknesses above it. -/
theorem integral_thickness (k : ℕ) :
    integralOfDiff n M r (thickness dA dB ps) k
      = integralOfDiff n M r dA k + integralOfDiff n M r dB k * ps := by
  have := integralOfDiff_linear (n := n) (M := M) (r := r) 1 ps dA dB k
  simp only [one_mul, mul_comm ps] at this
  exact this

/-- **The layer thicknesses integrate to the surface pressure**, for any integral operator, once
the coefficients have been rescaled. -/
theorem integral_thickness_surface (hB : integralOfDiff n M r dB n ≠ 0)
    (h : adjustmentFactor n M r p₀ dA (adjustedB n M r dB) ≠ 0) :
    let b := adjustedB n M r dB
    integralOfDiff n M r (thickness (adjustedA n M r p₀ dA b) b ps) n = ps := by
  intro b
  have h1 := integral_adjustedB hB
  rw [integral_thickness, integral_adjustedA h1 h, h1, zero_add, one_mul]

end Bjerknes.Column

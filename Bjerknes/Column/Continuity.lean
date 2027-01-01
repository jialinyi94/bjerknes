module

public import Bjerknes.Column.LayerCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuity equation with an integral operator

The finite-element branch of `GPCTY` (`arpifs/adiab/`, CY48R1.1): mass divergence, its integral and
the two vertical velocities.

* `hasDerivAt_pressure`: mass above a level changes by what flows in from the sides and through the
  level.
* `pressureVelocity_mul`: `VVEL` is the rate of change of pressure following the air, over pressure.
* `verticalFlux_surface`: nothing flows through the surface.
* `pressureVelocity_uniform`, `surfacePressureTendency_uniform`: the exact solution for uniform
  divergence.

The optional mass source from physics and the radiative upper boundary are left out; both are off in
the default dry step. `B k` and `p k` are the full-level `VBF` and `PRESF`. `v i` is the wind in
layer `i` times the gradient of surface pressure.

`k < n` is level `k + 1` of the program. `k = n` extends the same formulas to the surface, where the
program computes only the integral, not the vertical velocities.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Divergence of the mass flux in layer `i` (`DIVDP`); `D` is the divergence of the wind. -/
def fluxDivergence {K : Type*} [Field K] (D dp dB v : ℕ → K) (i : ℕ) : K := D i * dp i + dB i * v i

/-- Surface pressure tendency, by definition minus the flux divergence integrated over the column.
`GPCTY` returns the integral without the sign (`PSDVBC`); `LATTES` applies the sign. -/
def surfacePressureTendency {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r q : ℕ → K) : K :=
  -integralOfDiff n M r q n

/-- Vertical mass flux through level `k`, positive downwards (`EVEL`), for flux divergence `q`. -/
def verticalFlux {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r B q : ℕ → K) (k : ℕ) : K :=
  B k * integralOfDiff n M r q n - integralOfDiff n M r q k

/-- `ω / p` at level `k` (`VVEL`). -/
def pressureVelocity {K : Type*} [Field K] (n : ℕ) (M : ℕ → ℕ → K) (r B p v q : ℕ → K) (k : ℕ) : K :=
  (-integralOfDiff n M r q k + B k * v k) / p k

variable {n : ℕ} {M : ℕ → ℕ → ℝ} {r dA dB D v : ℕ → ℝ} {ps : ℝ}

/-- **Mass budget above level `k`.** If surface pressure follows its tendency, then the pressure at
level `k`, which is the mass above it times gravity, changes by what flows in from the sides minus
what leaves through the level. -/
theorem hasDerivAt_pressure {q : ℕ → ℝ} {ps : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt ps (surfacePressureTendency n M r q) t) (k : ℕ) :
    HasDerivAt (fun s => integralOfDiff n M r (thickness dA dB (ps s)) k)
      (-integralOfDiff n M r q k - verticalFlux n M r (integralOfDiff n M r dB) q k) t := by
  simp only [integral_thickness]
  refine ((h.const_mul (integralOfDiff n M r dB k)).const_add
    (integralOfDiff n M r dA k)).congr_deriv ?_
  rw [surfacePressureTendency, verticalFlux]
  ring

/-- **`VVEL` is the rate of change of pressure following the air**, divided by pressure: the change
at a fixed point, plus transport along the level, plus transport through it. -/
theorem pressureVelocity_mul {B p v q : ℕ → ℝ} {k : ℕ} (hp : p k ≠ 0) :
    pressureVelocity n M r B p v q k * p k
      = B k * surfacePressureTendency n M r q + B k * v k + verticalFlux n M r B q k := by
  rw [pressureVelocity, div_mul_cancel₀ _ hp, surfacePressureTendency, verticalFlux]
  ring

/-- No mass flows through the surface once `dB` has been rescaled. -/
theorem verticalFlux_surface (hB : integralOfDiff n M r dB n = 1) (q : ℕ → ℝ) :
    verticalFlux n M r (integralOfDiff n M r dB) q n = 0 := by
  rw [verticalFlux, hB]
  ring

/-- With uniform divergence `d` and no surface pressure gradient, the flux divergence above level `k`
is `d` times the pressure there. -/
theorem integral_fluxDivergence_uniform (d : ℝ) (k : ℕ) :
    integralOfDiff n M r (fluxDivergence (fun _ => d) (thickness dA dB ps) dB fun _ => 0) k
      = d * integralOfDiff n M r (thickness dA dB ps) k := by
  have := integralOfDiff_linear (n := n) (M := M) (r := r) d 0 (thickness dA dB ps) dB k
  rw [zero_mul, add_zero] at this
  rw [← this]
  congr 1
  funext i
  rw [fluxDivergence]
  ring

/-- **Uniform divergence** `d` with no surface pressure gradient gives `ω / p = -d` at every level. -/
theorem pressureVelocity_uniform (d : ℝ) {k : ℕ}
    (hp : integralOfDiff n M r (thickness dA dB ps) k ≠ 0) :
    pressureVelocity n M r (integralOfDiff n M r dB) (integralOfDiff n M r (thickness dA dB ps))
      (fun _ => 0) (fluxDivergence (fun _ => d) (thickness dA dB ps) dB fun _ => 0) k = -d := by
  rw [pressureVelocity, integral_fluxDivergence_uniform]
  field_simp
  ring

/-- The surface pressure then falls at the rate `d * ps`, once the coefficients are rescaled. -/
theorem surfacePressureTendency_uniform (d : ℝ) (hA : integralOfDiff n M r dA n = 0)
    (hB : integralOfDiff n M r dB n = 1) :
    surfacePressureTendency n M r
      (fluxDivergence (fun _ => d) (thickness dA dB ps) dB fun _ => 0) = -(d * ps) := by
  rw [surfacePressureTendency, integral_fluxDivergence_uniform, integral_thickness, hA, hB]
  ring

end Bjerknes.Column

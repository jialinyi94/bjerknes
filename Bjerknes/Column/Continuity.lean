module

public import Bjerknes.Column.LayerCoefficients

/-!
# Continuity equation with an integral operator

The finite-element branch of `GPCTY` (`arpifs/adiab/`, CY48R1.1): mass divergence, surface pressure
tendency and the two vertical velocities.

* `pressure_tendency_add_verticalFlux`: mass above a level changes by what flows in from the sides
  and through the level.
* `verticalFlux_surface`: nothing flows through the surface.
* `pressureVelocity_uniform`, `surfacePressureTendency_uniform`: the exact solution for uniform
  divergence.

The optional mass source from physics and the radiative upper boundary are left out; both are off in
the default dry step. `B k` and `p k` are the full-level `VBF` and `PRESF`. `v i` is the wind in
layer `i` times the gradient of surface pressure.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset

/-- Divergence of the mass flux in layer `i` (`DIVDP`); `D` is the divergence of the wind. -/
def fluxDivergence (D dp dB v : ℕ → ℝ) (i : ℕ) : ℝ := D i * dp i + dB i * v i

/-- Surface pressure tendency: minus the flux divergence integrated over the column. -/
def surfacePressureTendency (n : ℕ) (M : ℕ → ℕ → ℝ) (r q : ℕ → ℝ) : ℝ := -integralOfDiff n M r q n

/-- Vertical mass flux through level `k`, positive downwards (`EVEL`), for flux divergence `q`. -/
def verticalFlux (n : ℕ) (M : ℕ → ℕ → ℝ) (r B q : ℕ → ℝ) (k : ℕ) : ℝ :=
  B k * integralOfDiff n M r q n - integralOfDiff n M r q k

/-- `ω / p` at level `k` (`VVEL`). -/
noncomputable def pressureVelocity (n : ℕ) (M : ℕ → ℕ → ℝ) (r B p v q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-integralOfDiff n M r q k + B k * v k) / p k

variable {n : ℕ} {M : ℕ → ℕ → ℝ} {r dA dB D v : ℕ → ℝ} {ps : ℝ}

/-- **Mass budget above level `k`.** Since `p k = A k + B k * ps`, its tendency is `B k` times the
surface pressure tendency. -/
theorem pressure_tendency_add_verticalFlux (B q : ℕ → ℝ) (k : ℕ) :
    B k * surfacePressureTendency n M r q + verticalFlux n M r B q k
      = -integralOfDiff n M r q k := by
  rw [surfacePressureTendency, verticalFlux]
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

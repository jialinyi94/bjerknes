module

public import Bjerknes.Column.Continuity
public import Bjerknes.Dynamics.Diffusion
public import Bjerknes.Dynamics.SemiImplicitMatrix
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time step of the semi-Lagrangian scheme

How OpenIFS adds up the terms of an equation along the path of an air parcel (`arpifs/adiab/`, CY48R1.1). `R` is the
whole rate of change at the present time and `S` the part that the semi-implicit scheme treats implicitly, both
multiplied by half the time step. A prime marks the previous time. The defaults are: two time levels, the extrapolation
SETTLS, no first-order decentring (`VESL = 0`), and no decentring `ξ` of the implicit terms (`XIDT`). The program first
sets `XIDT` to 0.05, but then to 0 for finite elements in the vertical (`LVERTFE`) or a top above 1 hPa. The tendencies
of physics, which the same routines interpolate (`LSLPHY`), are not included.

* `LASURE`: half the time step. `LASSIE`: the implicit parts `linearU`, `linearV`, `linearTemperature`, and `siPressure`
  from `SemiImplicitMatrix.lean`.
* `LATTEX`, `LATTES`: the rates of change, with the terms for the height of the ground.
* `LATTEX_DNT`: `atDeparture` is interpolated to the departure point, `residual` is added at the arrival point. In the
  first time step there is no previous time; then the present values take its place. The program adds `residual` in two
  parts: `R` in `LAPINEB` and `(1 + ξ) * S` in `CPGLAG`, just before the transform to spectral space.

* `stepSum_exact`: **if the rates of change are linear functions of position and time, the scheme makes no error**, for
  a parcel that moves uniformly, with any decentring. A scheme of second order must have this property; the size of the
  error for other rates is not studied. It does not hold in the first time step.
* `residual_coriolis`: the implicit treatment removes the Coriolis terms from the extrapolated part, except for the
  decentring.
* `pressureRate_integral`: in the equation for surface pressure, added up over the column, **the pressure gradient drops
  out**. Divergence and the term for the height of the ground remain. This is for the terms at one grid point. The
  departure points of different layers lie in different columns, and for the terms there it does not hold in general.
-/

@[expose] public section

namespace Bjerknes.Advection

open Bjerknes.Column Bjerknes.Dynamics

/-- `LATTEX_DNT`, `ZXNLT0`: what remains of the rate of change without its implicit part. -/
def residual {K : Type*} [Field K] (ξ R S : K) : K := R + (1 + ξ) * S

/-- `LATTEX_DNT`, `PXL0`: the term that is interpolated linearly to the departure point. -/
def atDeparture {K : Type*} [Field K] (ξ R S R' S' : K) : K := R + (residual ξ R S - residual ξ R' S')

/-- The sum of all explicit terms: the quantity `x` and `atDeparture`, both at the departure point, and `residual` at
the arrival point. The semi-implicit solver then finds the new value `y` with `y + (1 + ξ) * S = stepSum`, where `S` is
the implicit part for `y`. -/
def stepSum {K : Type*} [Field K] (ξ x R S R' S' Ra Sa : K) : K := x + atDeparture ξ R S R' S' + residual ξ Ra Sa

/-- `LATTEX`: the rate of change of the eastward wind, from `a` for all forces except the Coriolis force. The northward
wind is `v` and the Coriolis parameter `f`. -/
def rateU {K : Type*} [Field K] (h a f v : K) : K := h * a + h * f * v

/-- The same for the northward wind. -/
def rateV {K : Type*} [Field K] (h a f u : K) : K := h * a - h * f * u

/-- `LASSIE` and `LATTEX`: the implicit part for the eastward wind, from the gradient `G` of the linear geopotential
(`siGeopotential`). -/
def linearU {K : Type*} [Field K] (h G f v : K) : K := h * (G - f * v)

/-- The same for the northward wind. -/
def linearV {K : Type*} [Field K] (h G f u : K) : K := h * (G + f * u)

/-- `LASSIE`: the implicit part for temperature, from `siTemperature`. It is multiplied by the gas constant `Rd` of dry
air over that of moist air, `R`, because the implicit variable is virtual temperature (`LSPRT`). -/
def linearTemperature {K : Type*} [Field K] (h Rd R t : K) : K := h * (Rd * t / R)

/-- `ZCMSLP` times the height of the ground: the logarithm of the ratio of sea-level to surface pressure, for an
atmosphere of constant temperature `Ts`. The geopotential of the ground is `φ`. -/
def groundTerm {K : Type*} [Field K] (Rd Ts φ : K) : K := 1 / (Rd * Ts) * φ

/-- `LATTES`, `ZMOY1SP`: the rate of change of the logarithm of surface pressure plus `groundTerm` in one layer, for the
wind times the gradient of the first, `vq`, and of the second, `vg`. The surface pressure is `ps`, and `P` is the
integral of the mass divergence over the column. -/
def pressureRate {K : Type*} [Field K] (h vq vg P ps : K) : K := h * (vq + vg) - h * (P / ps)

/-- `LATTEX`, `ZMOY1T`: the rate of change of temperature plus `c` times `groundTerm`, where `c` is `levelCorrection` in
the layer and `c₀`, `c₁` its values at the half levels above and below (`RCORDIH`). The rate of temperature alone is
`a`, and the vertical mass flux over the thickness of the layer is `w`. -/
def temperatureRate {K : Type*} [Field K] (h a c c₀ c₁ vg w g : K) : K := h * c * vg + h * a + h * (c₁ - c₀) * w * g

/-- **Coriolis terms.** With decentring `ξ` the residual keeps the part `-ξ` of them, without it, as by default,
nothing. -/
theorem residual_coriolis (ξ h a G f u v : ℝ) :
    residual ξ (rateU h a f v) (linearU h G f v) = h * (a + (1 + ξ) * G) - ξ * (h * f * v)
      ∧ residual ξ (rateV h a f u) (linearV h G f u) = h * (a + (1 + ξ) * G) + ξ * (h * f * u) := by
  constructor <;> simp only [residual, rateU, rateV, linearU, linearV] <;> ring

/-- **The pressure gradient drops out of the sum over the column above one grid point.** `M` and `r` are the integral
operator and its factors as in `Continuity.lean`, `dB` is the coefficient of surface pressure, and `v i` is the wind
times the gradient of surface pressure. What remains is the integral of divergence times layer thickness, and the term
for the ground. -/
theorem pressureRate_integral {n : ℕ} {M : ℕ → ℕ → ℝ} {r dB : ℕ → ℝ} (hB : integralOfDiff n M r dB n = 1)
    (h : ℝ) (D dp v vg : ℕ → ℝ) (ps : ℝ) :
    integralOfDiff n M r (fun i => dB i * pressureRate h (v i / ps) (vg i)
        (integralOfDiff n M r (fluxDivergence D dp dB v) n) ps) n
      = h * integralOfDiff n M r (fun i => dB i * vg i) n
        - h / ps * integralOfDiff n M r (fun i => D i * dp i) n := by
  have add (a b : ℕ → ℝ) : integralOfDiff n M r (fun i => a i + b i) n
      = integralOfDiff n M r a n + integralOfDiff n M r b n := by
    simpa using integralOfDiff_linear (M := M) (r := r) 1 1 a b n
  have mul (c : ℝ) (a : ℕ → ℝ) : integralOfDiff n M r (fun i => c * a i) n = c * integralOfDiff n M r a n := by
    simpa using integralOfDiff_linear (M := M) (r := r) c 0 a a n
  have split : integralOfDiff n M r (fluxDivergence D dp dB v) n
      = integralOfDiff n M r (fun i => D i * dp i) n + integralOfDiff n M r (fun i => dB i * v i) n := add _ _
  set P := integralOfDiff n M r (fluxDivergence D dp dB v) n with hP
  have e : (fun i => dB i * pressureRate h (v i / ps) (vg i) P ps)
      = fun i => (h / ps * (dB i * v i) + h * (dB i * vg i)) + -(h / ps * P) * dB i := by
    funext i; rw [pressureRate]; ring
  rw [e, add, add, mul, mul, mul, hB, split]
  ring

section Order

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function of position and time that is linear in both. -/
def linearField (c : ℝ) (ρ : E →ₗ[ℝ] ℝ) (b : ℝ) (y : E) (t : ℝ) : ℝ := c + ρ y + b * t

/-- **The scheme is exact for rates of change that are linear functions of position and time.** A parcel moves uniformly
from `D` at time 0 to `A` at time `2 * h`. Its value `x` changes at the rate `R`. Then the exact value at the end solves
the equation of the scheme, for any decentring `ξ` and any implicit part `S` that is a linear function too. -/
theorem stepSum_exact {h : ℝ} (hh : h ≠ 0) (D A : E) (c b c' b' ξ : ℝ) (ρ ρ' : E →ₗ[ℝ] ℝ) {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (linearField c ρ b (D + (t / (2 * h)) • (A - D)) t) t) :
    let R := fun y t => h * linearField c ρ b y t
    let S := fun y t => h * linearField c' ρ' b' y t
    x (2 * h) + (1 + ξ) * S A (2 * h)
      = stepSum ξ (x 0) (R D 0) (S D 0) (R D (-(2 * h))) (S D (-(2 * h))) (R A 0) (S A 0) := by
  intro R S
  set s := ρ (A - D) / (2 * h) + b with hs
  have d : ∀ t, HasDerivAt (fun t => x t - ((c + ρ D) * t + s * t ^ 2 / 2)) 0 t := fun t => by
    have q := ((hasDerivAt_id t).const_mul (c + ρ D)).add (((hasDerivAt_pow 2 t).const_mul s).div_const 2)
    refine ((hx t).sub q).congr_deriv ?_
    simp only [linearField, map_add, map_smul, smul_eq_mul, hs]
    push_cast
    ring
  have const := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) (2 * h) 0
  have e : ρ (A - D) = ρ A - ρ D := map_sub ρ A D
  have value : x (2 * h) = x 0 + (c + ρ D) * (2 * h) + s * (2 * h) ^ 2 / 2 := by
    linarith
  rw [value, hs, e]
  simp only [R, S, stepSum, atDeparture, residual, linearField]
  field_simp
  ring

end Order

end Bjerknes.Advection

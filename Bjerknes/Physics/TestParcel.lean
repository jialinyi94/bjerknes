module

public import Bjerknes.Physics.ConvectiveAdjustment
public import Bjerknes.Physics.Updraught
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# The test parcel that finds the cloud base

`CUBASEN` (`arpifs/phys_ec/cubasen.F90`, CY48R1.1) lets a small amount of air rise and looks whether a cloud forms.
The first parcel starts at the ground, if the surface makes the air there lighter. In the convection scheme parcels
from higher levels follow, and the lowest of these levels whose parcel makes a cloud of at least 200 hPa gives deep
convection (`IsDeparture`). Otherwise the cloud of the first parcel gives shallow convection. If that cloud is thicker
than 200 hPa, the program does not use it. The boundary layer scheme uses the first parcel alone.

* **Start.** The parcel from the ground is a little warmer and moister than the air around (`surfaceExcess`), and so
  it is lighter (`start_buoyant`). At the next level the excess is the same, but at most 1 K and 0.5 g/kg, and above
  that it is 0.2 K and 0.1 g/kg. In the lowest 60 hPa a parcel from above the ground begins with a mean over up to
  three levels, and then it can also be drier or heavier than the air around.
* **Mixing.** `exchanged` for the parcel from the ground, `replaced` for the others. **Both give a value between that
  of the parcel and that of the air around** (`exchanged_mem`, `replaced_mem`).
* **Speed.** `parcelEnergy` is the square of the vertical speed. The ascent ends where it is negative. **Without
  buoyancy the parcel goes on exactly if the number `m` of the mixing is at most one half**
  (`parcelEnergy_nonneg_iff`), which depends on the depth of the layer.
* **Cloud base.** If the parcel has cloud water for the first time, `basePressure` estimates the pressure at which it
  became saturated, from the level below. `basePressure_spec`: there the humidity at saturation, as a linear function
  of the pressure, is that of the parcel. **The slope leaves out that air at lower pressure holds more vapour at the
  same temperature** (`hasDerivAt_saturated`), so the estimated distance to the cloud base is shorter than with the
  full slope, where that is positive (`distance_le`). The program only uses it to take the nearer one of two levels.

The values of the constants and the formulas for the excess and the mixing are empirical; nothing is said about how
good they are. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

section Parcel

variable {K : Type*} [Field K] [LinearOrder K]

/-- `ZTEX` and `ZQEX`. `F` is the flux at the ground over the density, negative upward, `w` the vertical speed, and `x`
the smallest excess. -/
def surfaceExcess (F w x : K) : K := max (-(3 / 2) * F / w) x

/-- `ZMIX` for the parcel from the ground, in a layer of depth `dz` with its middle at the height `z`. In the boundary
layer scheme `a` is 3 inside the cloud, otherwise it is 1. -/
def surfaceShare (a dz z : K) : K := min 1 (1 / 2 * dz * (a * (0.8 / z + 2e-4)))

/-- `ZMIX` for the other parcels. `s` and `s'` are the humidity at saturation in the layer and in the lowest layer. -/
def departureShare (ε dz s s' : K) : K := min 1 (0.4 * ε * dz * min 1 ((s / s') ^ 3))

/-- `x` of the parcel after mixing with the air around, `e`, for the parcel from the ground. -/
def exchanged (m x e : K) : K := (x * (1 - m) + 2 * m * e) / (1 + m)

/-- The same for the other parcels. -/
def replaced (m x e : K) : K := x * (1 - m) + e * m

/-- `ZLU`: cloud water, after `d` has condensed. Half of it is taken out as precipitation. -/
def cloudLeft (l d : K) : K := 1 / 2 * (l + max d 0)

/-- `ZBUOH`. `h` is the warming by freezing that the program adds here. -/
def parcelBuoyancy (g R h T q l Te qe : K) : K := (updraughtBuoyancy R T q l 0 Te qe + h) * g / (Te * (1 + R * qe))

/-- `ZWU2H` at the upper level, from `k` at the lower level. `b` is the mean buoyancy. -/
def parcelEnergy (k m b dz : K) : K := (k * (1 - 2 * m) + 2 * b * dz) / (1 + 2 * m)

/-- What a layer adds to `PCAPE`. -/
def capePart (b dz : K) : K := max 0 (b * dz)

/-- Level `k` is the departure level of deep convection, `KDPL`. `d j` is the thickness of the cloud of the parcel from
level `j`, as a pressure difference, and `n` is the number of layers. -/
def IsDeparture (n top : ℕ) (d : ℕ → K) (D : K) (k : ℕ) : Prop :=
  (top ≤ k ∧ k < n ∧ D ≤ d k) ∧ ∀ j, k < j → j < n → d j < D

omit [Field K] in
theorem IsDeparture.unique {n top i k : ℕ} {d : ℕ → K} {D : K} (hi : IsDeparture n top d D i)
    (hk : IsDeparture n top d D k) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact absurd (hi.2 k h hk.1.2.1) hk.1.2.2.not_gt
  · exact h
  · exact absurd (hk.2 i h hi.1.2.1) hi.1.2.2.not_gt

variable [IsStrictOrderedRing K]

theorem start_buoyant {g R T q t x : K} (hg : 0 < g) (hR : 0 ≤ R) (hT : 0 < T) (hq : 0 ≤ q) (ht : 0 < t) (hx : 0 ≤ x) :
    0 < parcelBuoyancy g R 0 (T + t) (q + x) 0 T q := by
  have : 0 < updraughtBuoyancy R (T + t) (q + x) 0 0 T q := by
    have : updraughtBuoyancy R (T + t) (q + x) 0 0 T q = t * (1 + R * q) + (T + t) * (R * x) := by
      rw [updraughtBuoyancy]; ring
    rw [this]; positivity
  rw [parcelBuoyancy, add_zero]
  positivity

/-- The mixing counts the mean of the parcel's values at the two levels. -/
theorem exchanged_eq {m x e : K} (hm : 0 ≤ m) : exchanged m x e - x = 2 * m * (e - (x + exchanged m x e) / 2) := by
  have : 1 + m ≠ 0 := by positivity
  rw [exchanged]
  field_simp
  ring

theorem replaced_mem {m x e : K} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    min x e ≤ replaced m x e ∧ replaced m x e ≤ max x e := by
  have a := min_le_left x e
  have b := min_le_right x e
  have c := le_max_left x e
  have d := le_max_right x e
  have h1 : 0 ≤ 1 - m := sub_nonneg.2 h1
  rw [replaced]
  constructor
  · linarith [mul_le_mul_of_nonneg_right a h1, mul_le_mul_of_nonneg_right b h0]
  · linarith [mul_le_mul_of_nonneg_right c h1, mul_le_mul_of_nonneg_right d h0]

theorem exchanged_eq_replaced {m x e : K} (hm : 0 ≤ m) : exchanged m x e = replaced (2 * m / (1 + m)) x e := by
  have : 1 + m ≠ 0 := by positivity
  rw [exchanged, replaced]
  field_simp
  ring

theorem exchanged_mem {m x e : K} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    min x e ≤ exchanged m x e ∧ exchanged m x e ≤ max x e := by
  rw [exchanged_eq_replaced h0]
  refine replaced_mem (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-- The change of the energy is the work of the buoyancy less the loss by mixing. -/
theorem parcelEnergy_eq {k m b dz : K} (hm : 0 ≤ m) :
    parcelEnergy k m b dz - k = 2 * b * dz - 4 * m * ((k + parcelEnergy k m b dz) / 2) := by
  have : 1 + 2 * m ≠ 0 := by positivity
  rw [parcelEnergy]
  field_simp
  ring

theorem parcelEnergy_nonneg_iff {k m dz : K} (hk : 0 < k) (hm : 0 ≤ m) : 0 ≤ parcelEnergy k m 0 dz ↔ m ≤ 1 / 2 := by
  rw [parcelEnergy, mul_zero, zero_mul, add_zero, le_div_iff₀ (by positivity), zero_mul,
    mul_nonneg_iff_of_pos_left hk]
  constructor <;> intro h <;> linarith

/-- No water is made: what is condensed leaves the vapour. -/
theorem cloudLeft_le {l d q : K} (hl : 0 ≤ l) (hd : 0 ≤ d) : q - d + cloudLeft l d ≤ q + l := by
  rw [cloudLeft, max_eq_left hd]
  linarith

end Parcel

/-- `ZWS` at the ground. `u` is the friction velocity, `F` the flux of virtual temperature, negative upward, and `Φ` the
geopotential of the lowest boundary above the ground. -/
noncomputable def surfaceSpeed (u F Φ T : ℝ) : ℝ := 1.2 * (max u 0.1 ^ 3 - 1.5 * 0.4 * F * Φ / T) ^ (0.3333 : ℝ)

theorem hasDerivAt_overLiquid {T : ℝ} (hT : T ≠ 32.19) :
    HasDerivAt overLiquid (overLiquid T * (17.502 * (273.16 - 32.19) / (T - 32.19) ^ 2)) T := by
  have a : HasDerivAt (fun T : ℝ => 17.502 * (T - 273.16) / (T - 32.19))
      ((17.502 * 1 * (T - 32.19) - 17.502 * (T - 273.16) * 1) / (T - 32.19) ^ 2) T :=
    (((hasDerivAt_id T).sub_const _).const_mul _).div ((hasDerivAt_id T).sub_const _) (sub_ne_zero.2 hT)
  refine a.exp.congr_deriv ?_
  change growth 17.502 32.19 T * _ = growth 17.502 32.19 T * _
  congr 1
  ring

/-- The humidity of air with the vapour pressure `E p` at the pressure `p`. -/
theorem hasDerivAt_humidity {E : ℝ → ℝ} {E' p r : ℝ} (hp : 0 < p) (h : HasDerivAt E E' p) (hr : r * (E p / p) ≠ 1) :
    HasDerivAt (fun p => humidity r (E p / p)) ((E' * p - E p) / p ^ 2 / (1 - r * (E p / p)) ^ 2) p := by
  have h1 : HasDerivAt (fun p => E p / p) ((E' * p - E p * 1) / p ^ 2) p := h.div (hasDerivAt_id p) hp.ne'
  have h2 : 1 - r * (E p / p) ≠ 0 := sub_ne_zero.2 hr.symm
  have h3 := h1.div ((h1.const_mul r).const_sub 1) h2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · field_simp
    ring
  · simp [humidity, div_eq_mul_inv]

namespace Layer

variable (c : Layer) (f : ℝ → ℝ)

/-- `ZFAC`: the relative change of the vapour pressure at saturation with temperature. -/
noncomputable def relativeGrowth (T : ℝ) : ℝ :=
  f T * (17.502 * (273.16 - 32.19) / (T - 32.19) ^ 2) + (1 - f T) * (22.587 * (273.16 - -0.7) / (T - -0.7) ^ 2)

/-- `ZDQSDT * ZDTDP`: the change of the humidity at saturation with pressure, if the temperature changes as in dry air
that rises. `κ` is the gas constant of dry air over its heat capacity. -/
noncomputable def baseSlope (κ T : ℝ) : ℝ :=
  relativeGrowth f T * (1 / (1 - c.r * (c.e₀ * (f T * overLiquid T + (1 - f T) * overIce T) / c.p))) * c.saturated f T
    * (κ * T / c.p)

/-- `ZCBASE`. `c.p`, `T` and `q` belong to the level below the first cloud water. -/
noncomputable def basePressure (κ T q : ℝ) : ℝ := c.p + min 0 (q - c.saturated f T) / c.baseSlope f κ T

variable {c f} {κ T q : ℝ}

theorem basePressure_spec (h : q ≤ c.saturated f T) (h0 : c.baseSlope f κ T ≠ 0) :
    c.saturated f T + c.baseSlope f κ T * (c.basePressure f κ T q - c.p) = q := by
  rw [basePressure, min_eq_right (by linarith)]
  field_simp
  ring

theorem basePressure_le (h : 0 ≤ c.baseSlope f κ T) : c.basePressure f κ T q ≤ c.p := by
  have := div_nonpos_of_nonpos_of_nonneg (min_le_left 0 (q - c.saturated f T)) h
  rw [basePressure]; linarith

/-- **The full slope, where all is liquid and the cap on the vapour pressure does not act.** The last term is the one
that the program leaves out. -/
theorem hasDerivAt_saturated (hf : f T = 1) (hp : 0 < c.p) (hT : T ≠ 32.19)
    (hx : c.e₀ * overLiquid T / c.p ≤ 1 / 2) (hr : c.r * (c.e₀ * overLiquid T / c.p) ≠ 1) :
    HasDerivAt (fun p => humidity c.r (c.e₀ * overLiquid (T + κ * T / c.p * (p - c.p)) / p))
      (c.baseSlope f κ T - 1 / (1 - c.r * (c.e₀ * overLiquid T / c.p)) * c.saturated f T / c.p) c.p := by
  have h1 : HasDerivAt (fun p => T + κ * T / c.p * (p - c.p)) (κ * T / c.p) c.p := by
    simpa using (((hasDerivAt_id c.p).sub_const c.p).const_mul (κ * T / c.p)).const_add T
  have e : T + κ * T / c.p * (c.p - c.p) = T := by ring
  have h2 := (hasDerivAt_overLiquid hT).comp_of_eq c.p h1 e.symm
  have h3 := hasDerivAt_humidity hp (h2.const_mul c.e₀) (by simpa [e] using hr)
  have h4 : 1 - c.r * (c.e₀ * overLiquid T / c.p) ≠ 0 := sub_ne_zero.2 hr.symm
  have h5 : c.p - c.r * (c.e₀ * overLiquid T) ≠ 0 := fun h => h4 (by field_simp; linarith)
  have hT' := sub_ne_zero.2 hT
  refine h3.congr_deriv ?_
  rw [Function.comp_apply, e, baseSlope, relativeGrowth, saturated_liquid hf hx, hf, humidity]
  simp only [sub_self, zero_mul, one_mul, add_zero]
  field_simp

end Layer

/-- If a part `t` of the slope `D` is left out, the distance to the point with the humidity `q` becomes shorter. -/
theorem distance_le {s q D t : ℝ} (h : q ≤ s) (ht : 0 ≤ t) (hD : 0 < D - t) : (s - q) / D ≤ (s - q) / (D - t) :=
  div_le_div_of_nonneg_left (by linarith) hD (by linarith)

end Bjerknes.Physics

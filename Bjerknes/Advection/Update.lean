module

public import Bjerknes.Advection.Search
public import Bjerknes.Advection.TimeScheme
public import Bjerknes.Advection.Weno

/-!
# The new values after advection

The last part of the semi-Lagrangian step (`arpifs/adiab/`, CY48R1.1). For every variable OpenIFS chooses an
interpolation to the departure point, and then adds up the terms at both ends of the path. The semi-implicit solver
starts from the result.

* `LAITRE_GMV`, `LAITRE_GFL`, `LARCINB`: `wind`, `temperature`, `vapour`, `condensate` and `surface` interpolate a
  variable, `slow` the term `atDeparture` of `TimeScheme.lean`. `LARCINA` also uses `slow`, for the wind in the
  iteration for the departure point.
* `LAPINEB`: `newWind`, `newTemperature`, `newPressure`. The new values of water are the interpolated ones.
  These are the values after `CPGLAG` has added the implicit part, see `TimeScheme.lean`. Physics is not included.

* `wind_const` and the following theorems: **every interpolation keeps uniform fields**, for any weights.
* `vapour_mem`, `condensate_mem`: **water stays in the range of the eight points around the departure point**. So it
  stays non-negative.
* `newWind_speed`: **without forces the turning of the wind keeps its speed**.
* `newPressure_ground`: **advection over mountains does not change the surface pressure of an atmosphere in balance**.
  If the logarithm of surface pressure differs from place to place only by the term for the height of the ground, and
  nothing else acts, it does not change, wherever the departure points are.
* `newTemperature_ground`: if temperature with its correction depends on the level only, the interpolation sees only the
  variation with the level.
-/

@[expose] public section

namespace Bjerknes.Advection

open Bjerknes.Column

/-- Values of a variable on the four rows and four points around a departure point, for every level. -/
abbrev Around (K : Type*) := ℕ → Fin 4 → Fin 4 → K

/-- What `LAPINEA` hands over for one departure point: its position among the grid points, and the weights. `stencilAt`
builds it. -/
structure Stencil (K : Type*) where
  /-- The horizontal weights. -/
  w : HorizontalWeights K
  /-- `KLEV`: the first of the four levels. The point lies between the second and the third. -/
  level : ℕ
  /-- `PDVER`. -/
  dver : K
  /-- `PVINTW`: the vertical weights for the central, the lower and the upper four levels. -/
  plain : Fin 3 → Fin 3 → K
  /-- `PVINTWSLVF`: the same with the filter for temperature. -/
  filtered : Fin 3 → Fin 3 → K
  /-- `PCW`. -/
  parts : Fin 3 → K
  /-- `KNOWENO = 0`: the six levels around the point exist. -/
  six : Bool
  /-- The power in `LAITRI_WENO`. It depends on the arrival level. -/
  power : ℕ

section Definitions

variable {K : Type*} [Field K] [LinearOrder K] (s : Stencil K)

/-- `LAPINEA`, `LASCAW`: the weights for the departure point at longitude `l`, latitude `θ` and level coordinate `η`,
which lies between the levels `k` and `k + 1` of `n` (`levelBefore`). The four rows have latitudes `lat`, longitudes
`west` of the second point, and distances `step` between points. The coordinate of level `k` is `eta k`, and `strength`
is the one of the filter (`levelStrength`). -/
def stencilAt (n : ℕ) (eta strength : ℕ → K) (power : ℕ) (lat west step : Fin 4 → K) (θ l η : K) (k : ℕ) : Stencil K :=
  let first := ![k - 1, lowerStart n k, upperStart k]
  let plain := fun j => verticalWeight n eta (first j) η
  { w := pointWeights lat west step θ l
    level := k - 1
    dver := (η - eta k) / (eta (k + 1) - eta k)
    plain := plain
    filtered := fun j => if 1 ≤ first j ∧ first j + 3 ≤ n then
      filterWeights (fun i => eta (first j + i)) (strength (first j)) (plain j) else plain j
    parts := optimalWeight (fun i => eta (k - 2 + i)) η
    six := decide (3 ≤ k ∧ k + 3 ≤ n)
    power := power }

/-- Wind: `LAITRI` with the limiter in the horizontal. -/
def Stencil.wind (f : Around K) : K := full limit unlimited s.w (s.plain 0) fun k => f (s.level + k)

/-- `LAITRI_WENO`, with six levels where they exist, and a limiter `q` in the vertical. -/
def Stencil.high (low : K) (q : K → K → K → K) (v : Fin 3 → Fin 3 → K) (f : Around K) : K :=
  if s.six then full56 low limit q s.w s.parts s.power v fun k => f (s.level - 1 + k)
  else full48 limit q s.w (v 0) fun k => f (s.level + k)

/-- Temperature. -/
def Stencil.temperature (low : K) (f : Around K) : K := s.high low unlimited s.filtered f

/-- Water vapour. -/
def Stencil.vapour (low : K) (f : Around K) : K := s.high low limit s.plain f

/-- Cloud water, cloud ice, cloud fraction, rain and snow: `LAITRIQM3D`. -/
def Stencil.condensate (f : Around K) : K :=
  let p := fun k : Fin 4 => f (s.level + k)
  limitInner p (full unlimited unlimited s.w (s.plain 0) p)

/-- The logarithm of surface pressure: `LAIDDI`. -/
def Stencil.surface (f : Fin 4 → Fin 4 → K) : K := horizontal limit s.w f

/-- The terms from the right-hand sides, and the wind in the iteration for the departure point: `LAITLI`. -/
def Stencil.slow (f : Around K) : K := trilinear s.w s.dver fun k => f (s.level + k)

/-- `LAPINEB`: the two components of the wind, from the fields `U` and `V`, the terms `Lu` and `Lv` (`atDeparture`)
around the departure point, and the terms `ru` and `rv` (`residual`) at the arrival point. The numbers `c` and `e` are
`turnCos` and `turnSin`. -/
def newWind (c e : K) (U V Lu Lv : Around K) (ru rv : K) : K × K :=
  let u := s.wind U + s.slow Lu
  let v := s.wind V + s.slow Lv
  (ru + (c * u + e * v), rv + (-e * u + c * v))

/-- Temperature. The correction `c k` (`levelCorrection`) at level `k` times `groundTerm` `g` is added around the
departure point and subtracted at the arrival point. -/
def newTemperature (low : K) (c : ℕ → K) (T L : Around K) (g : Fin 4 → Fin 4 → K) (arrival : ℕ) (gA r : K) : K :=
  s.temperature low (fun k j i => T k j i + c k * g j i) + s.slow L + r - c arrival * gA

end Definitions

/-- The logarithm of surface pressure. Each arrival level `i` has its own departure point `s i`. The results are added
up over the column with the share `dB` of surface pressure in each layer, and the integral operator of the dynamics. As
everywhere in `Bjerknes/Column` the layers are counted from 0 here, so `s i`, `L i` and `r i` belong to level `i + 1`.
-/
def newPressure {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (M : ℕ → ℕ → K) (ρ dB : ℕ → K) (s : ℕ → Stencil K)
    (q g : ℕ → Fin 4 → Fin 4 → K) (L : ℕ → Around K) (r : ℕ → K) (gA : K) : K :=
  integralOfDiff n M ρ (fun i => dB i * ((s i).surface (fun j k => q i j k + g i j k) + (s i).slow (L i) + r i)) n - gA

/-! ### Uniform fields -/

variable (s : Stencil ℝ)

theorem limit_self (a : ℝ) : limit a a a = a := by simp [limit]

theorem weightedValue_const (w : Fin 3 → ℝ) (a : ℝ) : weightedValue w (fun _ => a) = a := by simp [weightedValue]

theorem linear_self (d a : ℝ) : linear d a a = a := by simp [linear]

theorem bilinear_const (w : HorizontalWeights ℝ) (a : ℝ) : bilinear w (fun _ _ => a) = a := by
  simp [bilinear, linear_self]

private theorem vec4 (a : ℝ) : ![a, a, a, a] = fun _ => a := by funext i; fin_cases i <;> rfl

theorem horizontal_const {q : ℝ → ℝ → ℝ → ℝ} (hq : ∀ a, q a a a = a) (w : HorizontalWeights ℝ) (a : ℝ) :
    horizontal q w (fun _ _ => a) = a := by
  simp [horizontal, linear_self, weightedValue_const, hq, vec4]

theorem weno_uniform (low : ℝ) (c : Fin 3 → ℝ) (α : ℕ) (v : Fin 3 → Fin 3 → ℝ) (a : ℝ) :
    weno low c α v (fun _ => a) = a := by
  have : ∀ k, part k (fun _ : Fin 6 => a) = fun _ => a := fun k => by
    fin_cases k <;> (funext i; fin_cases i <;> rfl)
  simp [weno, this, weightedValue_const]

theorem full_const {qh qv : ℝ → ℝ → ℝ → ℝ} (hh : ∀ a, qh a a a = a) (hv : ∀ a, qv a a a = a)
    (w : HorizontalWeights ℝ) (v : Fin 3 → ℝ) (a : ℝ) : full qh qv w v (fun _ _ _ => a) = a := by
  simp [full, horizontal_const hh, bilinear_const, vec4, weightedValue_const, hv]

theorem wind_const (a : ℝ) : s.wind (fun _ _ _ => a) = a := full_const limit_self (fun _ => rfl) _ _ _

theorem high_const (low : ℝ) {q : ℝ → ℝ → ℝ → ℝ} (hq : ∀ a, q a a a = a) (v : Fin 3 → Fin 3 → ℝ) (a : ℝ) :
    s.high low q v (fun _ _ _ => a) = a := by
  have six : ![a, a, a, a, a, a] = fun _ => a := by funext i; fin_cases i <;> rfl
  have u : ∀ b : ℝ, unlimited b b b = b := fun _ => rfl
  rw [Stencil.high]
  split
  · simp [full56, horizontal_const limit_self, horizontal_const u, bilinear_const, six, weno_uniform, hq]
  · simp [full48, horizontal_const limit_self, horizontal_const u, vec4, weightedValue_const, hq]

theorem temperature_const (low a : ℝ) : s.temperature low (fun _ _ _ => a) = a := high_const s low (fun _ => rfl) _ a

theorem vapour_const (low a : ℝ) : s.vapour low (fun _ _ _ => a) = a := high_const s low limit_self _ a

theorem condensate_const (a : ℝ) : s.condensate (fun _ _ _ => a) = a := by
  have h := limitInner_mem (f := fun _ _ _ : Fin 4 => a) (lo := a) (hi := a) (by simp)
    (full unlimited unlimited s.w (s.plain 0) fun _ _ _ => a)
  exact le_antisymm h.2 h.1

theorem surface_const (a : ℝ) : s.surface (fun _ _ => a) = a := horizontal_const limit_self _ _

theorem slow_const (a : ℝ) : s.slow (fun _ _ _ => a) = a := by
  simp [Stencil.slow, trilinear, bilinear_const, linear_self]

/-! ### Properties of the step -/

/-- **Water vapour stays in the range of the eight points around the departure point.** -/
theorem vapour_mem (low : ℝ) {f : Around ℝ} {lo hi : ℝ} (six : s.six = true → 1 ≤ s.level)
    (h : ∀ k ∈ Set.Icc 1 2, ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f (s.level + k) j i ∈ Set.Icc lo hi) : s.vapour low f ∈ Set.Icc lo hi := by
  rw [Stencil.vapour, Stencil.high]
  split
  · rename_i e
    have l := six e
    refine full56_limit_mem low s.w s.parts s.power s.plain fun k hk j hj i hi => ?_
    rcases hk with rfl | rfl
    · have := h 1 (by simp) j hj i hi
      rwa [show s.level + 1 = s.level - 1 + ((2 : Fin 6) : ℕ) by simp only [Fin.val_two]; omega] at this
    · have := h 2 (by simp) j hj i hi
      rwa [show s.level + 2 = s.level - 1 + ((3 : Fin 6) : ℕ) by
        rw [show ((3 : Fin 6) : ℕ) = 3 from rfl]; omega] at this
  · refine full48_limit_mem s.w (s.plain 0) fun k hk j hj i hi => ?_
    rcases hk with rfl | rfl
    · exact h 1 (by simp) j hj i hi
    · exact h 2 (by simp) j hj i hi

/-- **So do cloud water, cloud ice, cloud fraction, rain and snow.** -/
theorem condensate_mem {f : Around ℝ} {lo hi : ℝ}
    (h : ∀ k ∈ Set.Icc 1 2, ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f (s.level + k) j i ∈ Set.Icc lo hi) : s.condensate f ∈ Set.Icc lo hi := by
  refine limitInner_mem (fun k hk j hj i hi => ?_) _
  rcases hk with rfl | rfl
  · exact h 1 (by simp) j hj i hi
  · exact h 2 (by simp) j hj i hi

/-- **Without forces the wind is only turned, so it keeps its speed.** -/
theorem newWind_speed {lA θA lD θD : ℝ} (h : 1 + inner ℝ (position lD θD) (position lA θA) ≠ 0) (U V : Around ℝ) :
    let x := newWind s (turnCos lA θA lD θD) (turnSin lA θA lD θD) U V (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0
    x.1 ^ 2 + x.2 ^ 2 = s.wind U ^ 2 + s.wind V ^ 2 := by
  have t := turn_sq h
  simp only [newWind, slow_const, add_zero, zero_add]
  linear_combination (s.wind U ^ 2 + s.wind V ^ 2) * t

/-- **Temperature over mountains.** If the temperature with its correction depends on the level only, and nothing else
acts, then the height of the ground at the departure point does not matter. -/ theorem newTemperature_ground (low : ℝ)
{c : ℕ → ℝ} {T : Around ℝ} {g : Fin 4 → Fin 4 → ℝ} {C : ℕ → ℝ} (h : ∀ k j i, T k j i + c k * g j i = C k) (arrival : ℕ)
(gA : ℝ) : newTemperature s low c T (fun _ _ _ => 0) g arrival gA 0 = s.temperature low (fun k _ _ => C k) - c arrival *
gA := by simp only [newTemperature, h, slow_const, add_zero]

/-- **Surface pressure over mountains.** The logarithm of surface pressure at the arrival point is `qA`. -/
theorem newPressure_ground {n : ℕ} {M : ℕ → ℕ → ℝ} {ρ dB : ℕ → ℝ} (hB : integralOfDiff n M ρ dB n = 1)
    (s : ℕ → Stencil ℝ) {q g : ℕ → Fin 4 → Fin 4 → ℝ} {C qA gA : ℝ}
    (h : ∀ l j i, q l j i + g l j i = C) (hA : qA + gA = C) :
    newPressure n M ρ dB s q g (fun _ _ _ _ => 0) (fun _ => 0) gA = qA := by
  have e : integralOfDiff n M ρ (fun i => dB i * C) n = C * integralOfDiff n M ρ dB n := by
    simpa [mul_comm] using integralOfDiff_linear (M := M) (r := ρ) C 0 dB dB n
  simp only [newPressure, h, surface_const, slow_const, add_zero, e, hB, mul_one]
  linarith

end Bjerknes.Advection

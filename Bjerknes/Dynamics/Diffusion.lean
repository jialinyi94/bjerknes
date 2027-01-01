module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.Round

/-!
# Horizontal diffusion, spectral filter and friction near the top

CY48R1.1, hydrostatic, `LECMWF = .TRUE.`, semi-Lagrangian, no stretching, more than one layer. Then the
semi-Lagrangian diffusion, the nudging layer and the stochastic terms are off by default.

* `SPCHOR`: each wave with zonal wavenumber `m > 0` is divided by `1 + dt K`. Waves with `m = 0` are left
  alone (`LM0DAMP = .FALSE.`), and so are surface pressure and moisture.
  `abs_diffuse_le`: no wave grows.
  `diffuseTemperature_sub`: for temperature the program damps `T - c q`, where `q` is the logarithm of
  surface pressure and `c` is `RCORDIT`.
* `SURCORDI`: `hasDerivAt_referenceTemperature`: below the tropopause `c` is the derivative of a
  reference temperature in `q` at a fixed model level. The reference has a constant lapse rate. So in an
  atmosphere with that lapse rate, the part of `T` that comes only from the height of the surface is not
  damped, to first order. The temperature equation uses the same formula (`RCORDIF`, `RCORDIH`).
* `SUHDF_EC`, `SUHDIR`: `coefficient_nonneg`, `coefficient_zero`, `coefficient_mono`: the coefficients are
  not negative, are zero for the global mean and do not decrease with the total wavenumber.
* `SPFILT` multiplies only the vorticity of the pressure gradient; the divergence is left alone. The next step
  subtracts from the pressure gradient what the filter removed (`LGRADSP`). `filter_mem`: every factor lies in `(0, 1]`. `filter_strongest`: the
  strongest damping is not at the largest wavenumber.
* `FSPGLH`, `SURAYFRIC`: `friction_mem`: the zonal mean of the eastward wind is multiplied by a factor in
  `(0, 1]`. The northward wind is left alone.
-/

@[expose] public section

namespace Bjerknes.Dynamics

/-! ### Applying the coefficients -/

section Apply

/-- `SPCHOR` for vorticity and divergence, `LM0DAMP = .FALSE.`. `K` is `RDIVOR` or `RDIDIV`. -/
noncomputable def diffuse (m : ℕ) (dt K x : ℝ) : ℝ := if m = 0 then x else x / (1 + dt * K)

/-- `SPCHOR` for temperature. `K` is `RDITG`, `c` is `RCORDIT` and `q` is the logarithm of surface pressure. -/
noncomputable def diffuseTemperature (m : ℕ) (dt K c q T : ℝ) : ℝ :=
  if m = 0 then T else (T + c * q * dt * K) / (1 + dt * K)

variable {m : ℕ} {dt K : ℝ}

/-- The result satisfies the implicit equation `(x' - x) / dt = -K x'`. -/
theorem diffuse_sub (hm : m ≠ 0) (h : 0 ≤ dt * K) (x : ℝ) :
    diffuse m dt K x - x = -(dt * K * diffuse m dt K x) := by
  have : 1 + dt * K ≠ 0 := by positivity
  simp only [diffuse, hm, ite_false]
  field_simp
  ring

/-- **No wave grows.** -/
theorem abs_diffuse_le (h : 0 ≤ dt * K) (x : ℝ) : |diffuse m dt K x| ≤ |x| := by
  unfold diffuse
  split_ifs
  · rfl
  · rw [abs_div, abs_of_pos (by positivity : 0 < 1 + dt * K)]
    exact div_le_self (abs_nonneg x) (by linarith)

/-- **The program damps `T - c q`**, not `T`. -/
theorem diffuseTemperature_sub (h : 0 ≤ dt * K) (c q T : ℝ) :
    diffuseTemperature m dt K c q T - c * q = diffuse m dt K (T - c * q) := by
  have : 1 + dt * K ≠ 0 := by positivity
  unfold diffuseTemperature diffuse
  split_ifs
  · rfl
  · field_simp
    ring

end Apply

/-! ### The correction for temperature -/

section Correction

/-- Reference temperature at a model level where pressure is `A + B exp q`: `Ts (p / p₀) ^ α`. -/
noncomputable def referenceTemperature (Ts p₀ α A B q : ℝ) : ℝ := Ts * ((A + B * Real.exp q) / p₀) ^ α

/-- `RCORDIF`, if `A` and `B` are means of the two half levels, and `RCORDIH` at a half level (0 at the
top). `α` is `-RDTDZ1 * RD / RG`. -/
noncomputable def levelCorrection (Ts p₀ α A B : ℝ) : ℝ :=
  let p := A + B * p₀
  B * α * (Ts * (p / p₀) ^ α) * p₀ / p

/-- `RCORDIT`: the same, and zero above the tropopause, where the reference temperature is not higher than
`Tt` (`RTTROP`). -/
noncomputable def temperatureCorrection (Ts Tt p₀ α A B : ℝ) : ℝ :=
  if Tt < Ts * ((A + B * p₀) / p₀) ^ α then levelCorrection Ts p₀ α A B else 0

/-- **The correction is the derivative of the reference temperature** in the logarithm of surface pressure,
at a fixed model level and at the reference surface pressure. -/
theorem hasDerivAt_referenceTemperature {Ts p₀ α A B : ℝ} (hp₀ : 0 < p₀) (hp : 0 < A + B * p₀) :
    HasDerivAt (referenceTemperature Ts p₀ α A B) (levelCorrection Ts p₀ α A B) (Real.log p₀) := by
  have e : Real.exp (Real.log p₀) = p₀ := Real.exp_log hp₀
  have hx : (A + B * Real.exp (Real.log p₀)) / p₀ ≠ 0 := by rw [e]; positivity
  have h := ((((Real.hasDerivAt_exp (Real.log p₀)).const_mul B).const_add A).div_const p₀).rpow_const
    (p := α) (Or.inl hx) |>.const_mul Ts
  refine h.congr_deriv ?_
  simp only [levelCorrection, e]
  rw [Real.rpow_sub_one (by positivity)]
  field_simp

end Correction

/-! ### The coefficients -/

section Coefficients

/-- `SUHDIR`: time scale in seconds (`HDIRVOR`, `HDIRDIV` and `HDIRT`). Below 21 the program stops. -/
def timeScale (N : ℕ) : ℕ :=
  if 3999 ≤ N then 240 else if 2047 ≤ N then 450 else if 1279 ≤ N then 600 else if 799 ≤ N then 1200
  else if 511 ≤ N then 1800 else if 319 ≤ N then 2100 else if 255 ≤ N then 2500 else if 213 ≤ N then 2700
  else if 159 ≤ N then 5400 else if 106 ≤ N then 12570 else if 95 ≤ N then 15000 else if 63 ≤ N then 27000
  else if 42 ≤ N then 54000 else 108000

private theorem le_step {a x y : ℕ} {f : ℕ → ℕ} (h : x ≤ y) (hf : ∀ N, x ≤ f N) (N : ℕ) :
    x ≤ if a ≤ N then y else f N := by
  split_ifs
  exacts [h, hf N]

private theorem antitone_step {a x : ℕ} {f : ℕ → ℕ} (hx : ∀ N, x ≤ f N) (hf : Antitone f) :
    Antitone fun N => if a ≤ N then x else f N := fun N N' h => by
  dsimp only
  by_cases h' : a ≤ N'
  · rw [ite_eq_left h']
    split_ifs
    · rfl
    · exact hx N
  · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (h''.trans h))]
    exact hf h

/-- The time scale does not grow with the truncation. It belongs to the shortest wave. A fixed wave is damped
less at higher resolution, because the coefficient contains `(n / N) ^ 4`. -/
theorem timeScale_antitone : Antitone timeScale := by
  unfold timeScale
  repeat' first
    | exact antitone_const
    | refine antitone_step ?_ ?_
    | refine le_step (by norm_num) ?_
    | exact fun _ => by norm_num

theorem timeScale_pos (N : ℕ) : 0 < timeScale N := by
  have h : timeScale (max N 3999) ≤ timeScale N := timeScale_antitone (le_max_left _ _)
  rw [timeScale, ite_eq_left (le_max_right _ _)] at h
  omega

/-- `SQRT(n(n+1) / (N(N+1)))`. -/
noncomputable def waveRatio (N n : ℕ) : ℝ := √((n * (n + 1)) / (N * (N + 1)))

theorem waveRatio_nonneg (N n : ℕ) : 0 ≤ waveRatio N n := Real.sqrt_nonneg _

@[simp] theorem waveRatio_zero (N : ℕ) : waveRatio N 0 = 0 := by simp [waveRatio]

theorem waveRatio_mono (N : ℕ) : Monotone (waveRatio N) := fun n n' h => by
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  unfold waveRatio
  gcongr

/-- Strength of the sponge at a level: `Z_PDILEV`, with its lower limit `b` (`RBEGSPONGE`). If the top is
high enough (`LLMESO`) it depends on pressure, otherwise on the level number `j`, counted from 1. -/
noncomputable def spongeStrength (high : Prop) [Decidable high] (L : ℕ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  if high then max 9 (1 + 7.5 * (3 - Real.logb 10 (p j)))
  else min 16 ((if L = 19 then 2 else 1.3) ^ ((if L = 19 then 6 else min 9 L) - j))

/-- `RBEGSPONGE`. -/
noncomputable def spongeLimit (high : Prop) [Decidable high] : ℝ := if high then 9 else 1

/-- `PDISPEL` with `REXPDH = 4`, for `s = Z_PDILEV - RBEGSPONGE`. -/
noncomputable def dispersion (M n : ℕ) (s : ℝ) : ℝ := waveRatio M n ^ 4 * s + waveRatio M n ^ 4

/-- Background diffusion on a grid that is not linear (`LSPECVIS`). -/
noncomputable def spectralViscosity (N : ℕ) (dt : ℝ) (n : ℕ) : ℝ :=
  let g := if 1999 ≤ N then N - 800 else N / 2
  if g < n then
    1 / (2 * N) / dt * ((n * (n + 1)) / (N * (N + 1))) ^ 2
      * Real.exp (-0.5 * ((n : ℝ) - N) ^ 2 / ((n : ℝ) - g) ^ 2) ^ 2
  else 0

/-- A coefficient of `SUHDF_EC`. `s` is `Z_PDILEV - RBEGSPONGE`, `τ` the time scale, `linear` says that the
grid is linear (`LHDIFFM`, `NDGLG ≤ NSMAX + 1`), `M` is `ISMAX` (`NSMAX` on a linear grid, otherwise
`NDGLG - 1`), and `extra` is the additional damping in the
sponge: `extraVorticity`, `extraDivergence`, or zero for temperature. -/
noncomputable def coefficient (linear : Prop) [Decidable linear] (N M : ℕ) (dt τ s : ℝ)
    (extra : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if 0 < s then
    if linear then max ((dispersion M n s + extra n) / τ) (dispersion N n s / (6 * dt))
    else (dispersion M n s + extra n) / τ
  else if linear then dispersion N n s / (6 * dt) else 0)
    + if linear then 0 else spectralViscosity N dt n

/-- Additional damping of divergence in the sponge (`PDISPEX_L91`, `PDISPEX`), for `L` levels. `k` is
`KLSPONGE`: 16 below 60 levels, 8 below 91, 10 below 137, otherwise 14. -/
noncomputable def extraDivergence (high : Prop) [Decidable high] (L M : ℕ) (k : ℝ) (j n : ℕ) : ℝ :=
  if high then
    if 91 ≤ L then waveRatio M n * max (k - j) 0
    else if 200 < M then 5 * waveRatio M n ^ 2 * max (k - j) 0 else 0
  else 0

/-- Additional damping of vorticity at the two highest levels, with 137 levels or more
(`PDISPEX_VOR_L137`). -/
noncomputable def extraVorticity (high : Prop) [Decidable high] (L j n : ℕ) : ℝ :=
  if high ∧ 137 ≤ L then waveRatio 255 n ^ 4 * max (3 - j : ℝ) 0 else 0

theorem dispersion_nonneg (M n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ dispersion M n s := by
  have := waveRatio_nonneg M n
  unfold dispersion
  positivity

theorem dispersion_mono (M : ℕ) {s : ℝ} (hs : 0 ≤ s) : Monotone (dispersion M · s) := fun n n' h => by
  have := waveRatio_nonneg M n
  have := waveRatio_mono M h
  dsimp only [dispersion]
  gcongr

theorem spectralViscosity_nonneg (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) :
    0 ≤ spectralViscosity N dt n := by
  unfold spectralViscosity
  dsimp only
  split_ifs <;> positivity

theorem spectralViscosity_mono {N : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) {n n' : ℕ} (h : n ≤ n') (hN : n' ≤ N) :
    spectralViscosity N dt n ≤ spectralViscosity N dt n' := by
  unfold spectralViscosity
  dsimp only
  generalize (if 1999 ≤ N then N - 800 else N / 2) = g
  rcases lt_or_ge g n with hg | hg
  · simp only [hg, hg.trans_le h, ite_true]
    have h₁ : (g : ℝ) < n := by exact_mod_cast hg
    have h₂ : (n : ℝ) ≤ n' := by exact_mod_cast h
    have h₃ : (n' : ℝ) ≤ N := by exact_mod_cast hN
    have key : ((n' : ℝ) - N) ^ 2 / ((n' : ℝ) - g) ^ 2 ≤ ((n : ℝ) - N) ^ 2 / ((n : ℝ) - g) ^ 2 := by
      have : 0 < (n : ℝ) - g := by linarith
      have hsq : ((n' : ℝ) - N) ^ 2 ≤ ((n : ℝ) - N) ^ 2 := by nlinarith
      gcongr
    have : Real.exp (-0.5 * ((n : ℝ) - N) ^ 2 / ((n : ℝ) - g) ^ 2)
        ≤ Real.exp (-0.5 * ((n' : ℝ) - N) ^ 2 / ((n' : ℝ) - g) ^ 2) := by
      rw [Real.exp_le_exp, mul_div_assoc, mul_div_assoc]
      linarith
    gcongr
  · rw [ite_eq_right (not_lt.2 hg)]
    split_ifs <;> positivity

variable {linear : Prop} [Decidable linear] {N M : ℕ} {dt τ s : ℝ} {extra : ℕ → ℝ}

/-- **No coefficient is negative.** -/
theorem coefficient_nonneg (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (he : ∀ n, 0 ≤ extra n) (n : ℕ) :
    0 ≤ coefficient linear N M dt τ s extra n := by
  have h₁ := dispersion_nonneg M n hs
  have h₂ := dispersion_nonneg N n hs
  have h₃ := spectralViscosity_nonneg N hdt n
  have h₄ := he n
  unfold coefficient
  split_ifs <;> positivity

/-- **The global mean is not damped**, for any choice of `LM0DAMP`. -/
theorem coefficient_zero (he : extra 0 = 0) : coefficient linear N M dt τ s extra 0 = 0 := by
  simp [coefficient, dispersion, spectralViscosity, he]

/-- **Shorter waves are never damped less**, up to the truncation. -/
theorem coefficient_mono (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (he : Monotone extra) {n n' : ℕ}
    (h : n ≤ n') (hN : n' ≤ N) :
    coefficient linear N M dt τ s extra n ≤ coefficient linear N M dt τ s extra n' := by
  have h₁ : dispersion M n s ≤ dispersion M n' s := dispersion_mono M hs h
  have h₂ : dispersion N n s ≤ dispersion N n' s := dispersion_mono N hs h
  have h₃ := spectralViscosity_mono hdt h hN
  have h₄ := he h
  unfold coefficient
  split_ifs <;> gcongr

theorem extraDivergence_mono (high : Prop) [Decidable high] (L M : ℕ) (k : ℝ) (j : ℕ) :
    Monotone (extraDivergence high L M k j) := fun n n' h => by
  have := waveRatio_nonneg M n
  have := waveRatio_mono M h
  unfold extraDivergence
  split_ifs
  · gcongr
  · gcongr
  · rfl
  · rfl

theorem extraVorticity_mono (high : Prop) [Decidable high] (L j : ℕ) :
    Monotone (extraVorticity high L j) := fun n n' h => by
  have := waveRatio_nonneg 255 n
  have := waveRatio_mono 255 h
  unfold extraVorticity
  split_ifs
  · gcongr
  · rfl

theorem extraDivergence_zero (high : Prop) [Decidable high] (L M : ℕ) (k : ℝ) (j : ℕ) :
    extraDivergence high L M k j 0 = 0 := by
  simp [extraDivergence]

theorem extraVorticity_zero (high : Prop) [Decidable high] (L j : ℕ) :
    extraVorticity high L j 0 = 0 := by
  simp [extraVorticity]

/-- `Z_PDILEV` is never below its lower limit. -/
theorem spongeLimit_le (high : Prop) [Decidable high] (L : ℕ) (p : ℕ → ℝ) (j : ℕ) :
    spongeLimit high ≤ spongeStrength high L p j := by
  unfold spongeLimit spongeStrength
  split_ifs
  · exact le_max_left _ _
  all_goals exact le_min (by norm_num) (one_le_pow₀ (by norm_num))

end Coefficients

/-! ### The filter of the pressure gradient -/

section Filter

/-- `IGG`; `round` is `NINT`. -/
noncomputable def filterStart (N : ℕ) : ℤ := round (2 * N / 3 : ℝ) - 1

/-- `ISHIFT`. -/
noncomputable def filterShift (N : ℕ) : ℤ := round (0.83 * N : ℝ) - filterStart N

/-- `ZFAC`. -/
noncomputable def filterStrength (N n : ℕ) : ℝ :=
  let i : ℤ := n + filterShift N
  if filterStart N < i then
    32 * Real.exp (-0.5 * (((i : ℝ) - N) ^ 2 / ((i : ℝ) - filterStart N) ^ 2)) else 0

/-- The factor of `SPFILT`, for the vorticity of the pressure gradient. -/
noncomputable def filter (N n : ℕ) : ℝ := 1 / (1 + filterStrength N n * filterStrength N n)

theorem filterStrength_nonneg (N n : ℕ) : 0 ≤ filterStrength N n := by
  unfold filterStrength
  dsimp only
  split_ifs <;> positivity

theorem filterStrength_le (N n : ℕ) : filterStrength N n ≤ 32 := by
  unfold filterStrength
  dsimp only
  split_ifs
  · have := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (((n + filterShift N : ℤ) : ℝ) - N) ^ 2
        / (((n + filterShift N : ℤ) : ℝ) - filterStart N) ^ 2 := by positivity
      linarith : -0.5 * ((((n + filterShift N : ℤ) : ℝ) - N) ^ 2
        / (((n + filterShift N : ℤ) : ℝ) - filterStart N) ^ 2) ≤ 0)
    linarith
  · norm_num

/-- **Every factor of the filter lies in `(0, 1]`.** -/
theorem filter_mem (N n : ℕ) : 0 < filter N n ∧ filter N n ≤ 1 := by
  have h := mul_self_nonneg (filterStrength N n)
  unfold filter
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- **The filter is strongest at a wavenumber below the truncation**, `N - ISHIFT`, about `0.84 N`. The
largest wavenumber is damped a little less. -/
theorem filter_strongest {N : ℕ} (hN : 3 ≤ N) :
    ∃ n < N, (n : ℤ) = N - filterShift N ∧ (∀ k, filter N n ≤ filter N k) ∧ filter N n < filter N N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := abs_le.1 (abs_sub_round (2 * N / 3 : ℝ))
  have h₂ := abs_le.1 (abs_sub_round (0.83 * N : ℝ))
  have hg : filterStart N < N := by
    have : (filterStart N : ℝ) < N := by
      rw [filterStart]
      push_cast
      linarith [h₁.1]
    exact_mod_cast this
  have hs : 0 < filterShift N := by
    have : (0 : ℝ) < (filterShift N : ℝ) := by
      rw [filterShift, filterStart]
      push_cast
      linarith [h₁.1, h₂.2]
    exact_mod_cast this
  have hs' : filterShift N ≤ N := by
    have : (filterShift N : ℝ) ≤ N := by
      rw [filterShift, filterStart]
      push_cast
      linarith [h₁.2, h₂.1]
    exact_mod_cast this
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hs')
  have top : filterStrength N n = 32 := by
    have : (n : ℤ) + filterShift N = N := by omega
    simp [filterStrength, this, hg]
  have last : filterStrength N N < 32 := by
    have hlt : filterStart N < (N : ℤ) + filterShift N := by omega
    have pos : (0 : ℝ) < filterShift N := by exact_mod_cast hs
    have hlt' : (0 : ℝ) < N + filterShift N - filterStart N := by
      have : (filterStart N : ℝ) < ((N + filterShift N : ℤ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    simp only [filterStrength, hlt, ite_true]
    push_cast
    have : 0 < ((N : ℝ) + filterShift N - N) ^ 2 / ((N : ℝ) + filterShift N - filterStart N) ^ 2 := by
      rw [add_sub_cancel_left]
      positivity
    have := Real.exp_lt_one_iff.2 (by linarith : -0.5 * (((N : ℝ) + filterShift N - N) ^ 2
      / ((N : ℝ) + filterShift N - filterStart N) ^ 2) < 0)
    linarith
  refine ⟨n, by omega, hn.symm, fun k => ?_, ?_⟩
  · have := filterStrength_nonneg N k
    have := filterStrength_le N k
    unfold filter
    rw [top]
    gcongr
  · have := filterStrength_nonneg N N
    unfold filter
    rw [top]
    gcongr

end Filter

/-! ### Friction near the top -/

section Friction

/-- `RKRF` of `SURAYFRIC`, `LRFRIC = .TRUE.` (91 levels or fewer). `p` is the pressure at the level, `pTop` the
pressure at the highest level; `RRFZ1 = 61`, `RRFTAU` is three days, `RRFPLM = 990` Pa. -/
noncomputable def frictionRate (pTop p : ℝ) : ℝ :=
  if pTop < 990 ∧ p < 990 then (1 - Real.tanh ((61 - 7 * Real.log (1e5 / p)) / 7.7)) / (3 * 86400) else 0

theorem frictionRate_nonneg (pTop p : ℝ) : 0 ≤ frictionRate pTop p := by
  unfold frictionRate
  split_ifs
  · have := (Real.tanh_lt_one ((61 - 7 * Real.log (1e5 / p)) / 7.7)).le
    have : 0 ≤ 1 - Real.tanh ((61 - 7 * Real.log (1e5 / p)) / 7.7) := by linarith
    positivity
  · rfl

/-- The factor of `FSPGLH` for the eastward wind and zonal wavenumber 0. `c2` is the squared cosine of latitude. -/
noncomputable def friction (dt K c2 : ℝ) : ℝ := 1 / (1 + K * c2 ^ 6 * dt)

/-- **The friction never speeds up the zonal mean of the eastward wind.** -/
theorem friction_mem {dt K c2 : ℝ} (hdt : 0 ≤ dt) (hK : 0 ≤ K) :
    0 < friction dt K c2 ∧ friction dt K c2 ≤ 1 := by
  have : 0 ≤ K * c2 ^ 6 * dt := by positivity
  unfold friction
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

end Friction

end Bjerknes.Dynamics

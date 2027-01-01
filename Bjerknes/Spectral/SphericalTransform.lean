module

public import Bjerknes.Spectral.Fourier
public import Bjerknes.Spectral.Wind

/-!
# The spectral transform of a whole field

The Legendre transform for each zonal wavenumber (`LTINV`, `LTDIR`) and the Fourier transform along each row (`FTINV`,
`FTDIR`) together, for a triangular truncation `N` on `2 H` Gaussian rows.
(`contrib/ectrans/src/trans/internal/`, CY48R1.1.)

* `toSpectral_toGrid`: **a scalar field comes back.**
* `sum_sq_toGrid`: **the mean square** of a scalar, with the Gaussian weights, is the same on the grid and in spectral
  space.
* `vorticity_divergence_toGridWind`: **vorticity and divergence come back** from the wind on the grid.
* `toGridWind_back`: **so does such a wind** from its vorticity and divergence.
* `eastWestDerivative_eq`, `windOnGrid_northSouthDerivative`: `FSC` gives the derivatives to the east and to the north.

All need more than `N` rows, and more than `2 N` points on every row. Then `SETUP_GEOM` keeps every wavenumber on every
row, if the grid is full or linear. Reduced grids have shorter rows near the poles, and there the program drops large
wavenumbers. See `analysis_synthesis_iff` for what this means.

Everything is in exact arithmetic. The coefficients for `m = 0` must be real: the program takes their
imaginary parts as zero. How the program stores and distributes the data is not described.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset Complex

variable {N H : ℕ} {L : Fin (H + H) → ℕ}

/-- A scalar field on the grid. `x m n` are the spectral coefficients for `0 ≤ m ≤ n ≤ N`, and row `j` has `L j`
points. -/
noncomputable def toGrid (N : ℕ) (L : Fin (H + H) → ℕ) (x : ℕ → ℕ → ℂ) (j : Fin (H + H)) (i : Fin (L j)) : ℝ :=
  fourierSynthesis N (fun m => synthesis m N (x m) (latitude (H + H) j)) (longitude (L j) i)

/-- The spectral coefficients of a field on the grid, for `m ≤ n ≤ N`. -/
noncomputable def toSpectral (g : ∀ j : Fin (H + H), Fin (L j) → ℝ) (m : ℕ) : ℕ → ℂ :=
  analysis m H H fun j => fourierAnalysis (g j) m

theorem im_synthesis {m : ℕ} {x : ℕ → ℂ} (h : ∀ n, (x n).im = 0) (μ : ℝ) : (synthesis m N x μ).im = 0 := by
  rw [synthesis, im_sum]
  exact sum_eq_zero fun n _ => by rw [im_ofReal_mul, h, mul_zero]

/-- **A scalar field comes back.** -/
theorem toSpectral_toGrid {x : ℕ → ℕ → ℂ} (h0 : ∀ n, (x 0 n).im = 0) (hN : N < H + H) (hL : ∀ j, 2 * N < L j)
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N) : toSpectral (toGrid N L x) m n = x m n := by
  rw [← analysis_synthesis_eq hN (x m) (Finset.mem_Icc.2 ⟨hm, hn⟩), toSpectral]
  congr 1
  funext j
  exact fourierAnalysis_synthesis (F := fun m => synthesis m N (x m) _) (im_synthesis h0 _) (hL j) (hm.trans hn)

/-- **The mean square** with the Gaussian weights is the same on the grid and in spectral space. Wavenumbers `m > 0` count
twice, because the program does not store those with `m < 0`. -/
theorem sum_sq_toGrid {x : ℕ → ℕ → ℂ} (h0 : ∀ n, (x 0 n).im = 0) (hN : N < H + H) (hL : ∀ j, 2 * N < L j) :
    ∑ j, latitudeWeight (H + H) j * ((∑ i, toGrid N L x j i ^ 2) / L j)
      = ∑ n ∈ Icc 0 N, normSq (x 0 n) + ∑ m ∈ Icc 1 N, 2 * ∑ n ∈ Icc m N, normSq (x m n) := by
  have row (j : Fin (H + H)) := sum_sq_fourierSynthesis (F := fun m => synthesis m N (x m) (latitude (H + H) j))
    (im_synthesis h0 _) (hL j)
  simp only [toGrid, row, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := univ), sum_normSq_synthesis hN]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, ← sum_normSq_synthesis hN, mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- `PEWDERS` of `FSC`: Fourier coefficients of the derivative in the east-west direction. `PUVDERS` is the same for
the wind, after its own scaling. -/
noncomputable def eastWestDerivative {K : ℕ} (a : ℝ) (F : ℕ → ℂ) (j : Fin K) (m : ℕ) : ℂ := m * I * F m * inverseCosine a j

/-- **The derivative in the east-west direction** on a sphere of radius `a`. -/
theorem eastWestDerivative_eq {K : ℕ} (M : ℕ) (a : ℝ) (F : ℕ → ℂ) (j : Fin K) (l : ℝ) :
    fourierSynthesis M (eastWestDerivative a F j) l = deriv (fourierSynthesis M F) l * inverseCosine a j := by
  rw [(hasDerivAt_fourierSynthesis M F l).deriv, ← fourierSynthesis_mul_ofReal]
  rfl

/-- `PNSDERS` of `FSC`: **the derivative to the north**, `cos θ / a` times the derivative in `μ = sin θ`. -/
theorem windOnGrid_northSouthDerivative {m : ℕ} {x : ℕ → ℂ} (a : ℝ) (hx : ∀ n, N < n → x n = 0) (j : Fin (H + H)) :
    windOnGrid m N H a (northSouthDerivative m x) j
      = (√(1 - latitude (H + H) j ^ 2) / a : ℝ) * deriv (synthesis m N x) (latitude (H + H) j) := by
  have h := one_sub_latitude_sq_pos j
  rw [windOnGrid, synthesis_northSouthDerivative_eq hx (by linarith), inverseCosine, mul_right_comm, ← ofReal_mul]
  congr 2
  nth_rw 1 [← Real.mul_self_sqrt h.le]
  have := Real.sqrt_pos.2 h
  field_simp

/-! ### Wind -/

/-- A wind component on the grid, from its coefficients. -/
noncomputable def toGridWind (N : ℕ) (L : Fin (H + H) → ℕ) (a : ℝ) (U : ℕ → ℕ → ℂ) (j : Fin (H + H)) (i : Fin (L j)) :
    ℝ := fourierSynthesis N (fun m => windOnGrid m N H a (U m) j) (longitude (L j) i)

/-- Its coefficients, divided by `a cos θ`. -/
noncomputable def toSpectralWind (a : ℝ) (g : ∀ j : Fin (H + H), Fin (L j) → ℝ) (m : ℕ) : ℕ → ℂ :=
  windCoefficients m H a fun j => fourierAnalysis (g j) m

theorem im_zonalWind {ζ δ : ℕ → ℂ} (a : ℝ) (hζ : ∀ n, (ζ n).im = 0) (n : ℕ) : (zonalWind 0 a ζ δ n).im = 0 := by
  simp only [zonalWind, Nat.cast_zero, zero_mul, zero_add, sub_im, im_ofReal_mul, hζ, mul_zero, sub_self]

theorem im_meridionalWind {ζ δ : ℕ → ℂ} (a : ℝ) (hδ : ∀ n, (δ n).im = 0) (n : ℕ) :
    (meridionalWind 0 a ζ δ n).im = 0 := by
  rw [meridionalWind_eq]
  exact im_zonalWind a (fun n => by rw [Pi.neg_apply, neg_im, hδ, neg_zero]) n

private theorem toSpectralWind_toGridWind {U : ℕ → ℕ → ℂ} (a : ℝ) (h0 : ∀ n, (U 0 n).im = 0) (hL : ∀ j, 2 * N < L j)
    {m : ℕ} (hm : m ≤ N) :
    toSpectralWind a (toGridWind N L a U) m = windCoefficients m H a (windOnGrid m N H a (U m)) := by
  rw [toSpectralWind]
  congr 1
  funext j
  exact fourierAnalysis_synthesis (F := fun m => windOnGrid m N H a (U m) j)
    (by rw [windOnGrid, mul_comm, im_ofReal_mul, im_synthesis h0, mul_zero]) (hL j) hm

variable {a : ℝ} {ζ δ : ℕ → ℕ → ℂ}

/-- **Vorticity and divergence come back from the wind on the grid.** -/
theorem vorticity_divergence_toGridWind (ha : a ≠ 0) (hζ0 : ∀ n, (ζ 0 n).im = 0) (hδ0 : ∀ n, (δ 0 n).im = 0)
    (hζ : ∀ m n, N < n → ζ m n = 0) (hδ : ∀ m n, N < n → δ m n = 0) (hN : N < H + H) (hL : ∀ j, 2 * N < L j)
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
    let U := toSpectralWind a (toGridWind N L a fun m => zonalWind m a (ζ m) (δ m)) m
    let V := toSpectralWind a (toGridWind N L a fun m => meridionalWind m a (ζ m) (δ m)) m
    vorticity m U V n = (if n = 0 then 0 else ζ m n) ∧ divergence m U V n = if n = 0 then 0 else δ m n := by
  have h : n ∈ Icc m N := Finset.mem_Icc.2 ⟨hm, hn⟩
  dsimp only
  rw [toSpectralWind_toGridWind a (im_zonalWind a hζ0) hL (hm.trans hn),
    toSpectralWind_toGridWind a (im_meridionalWind a hδ0) hL (hm.trans hn)]
  exact ⟨vorticity_windOnGrid ha hN (hζ m) (hδ m) h, divergence_windOnGrid ha hN (hζ m) (hδ m) h⟩

private theorem toGridWind_congr {U U' : ℕ → ℕ → ℂ} (h : ∀ m n, m ≤ N → m ≤ n → U m n = U' m n) :
    toGridWind N L a U = toGridWind N L a U' := by
  have h' (m : ℕ) (hm : m ≤ N) (j : Fin (H + H)) : windOnGrid m N H a (U m) j = windOnGrid m N H a (U' m) j := by
    simp only [windOnGrid, synthesis]
    rw [sum_congr rfl fun n hn => by rw [h m n hm (Finset.mem_Icc.1 hn).1]]
  funext j i
  simp only [toGridWind, fourierSynthesis, h' 0 (Nat.zero_le _)]
  congr 1
  exact sum_congr rfl fun m hm => by rw [h' m (Finset.mem_Icc.1 hm).2]

/-- **A wind made from vorticity and divergence comes back from them.** -/
theorem toGridWind_back (ha : a ≠ 0) (hζ0 : ∀ n, (ζ 0 n).im = 0) (hδ0 : ∀ n, (δ 0 n).im = 0)
    (hζ : ∀ m n, N < n → ζ m n = 0) (hδ : ∀ m n, N < n → δ m n = 0) (hN : N < H + H) (hL : ∀ j, 2 * N < L j) :
    let u := toGridWind N L a fun m => zonalWind m a (ζ m) (δ m)
    let v := toGridWind N L a fun m => meridionalWind m a (ζ m) (δ m)
    let ζ' := fun m n => if n ≤ N then vorticity m (toSpectralWind a u m) (toSpectralWind a v m) n else 0
    let δ' := fun m n => if n ≤ N then divergence m (toSpectralWind a u m) (toSpectralWind a v m) n else 0
    (toGridWind N L a fun m => zonalWind m a (ζ' m) (δ' m)) = u
      ∧ (toGridWind N L a fun m => meridionalWind m a (ζ' m) (δ' m)) = v := by
  have eU {m : ℕ} (hm : m ≤ N) := toSpectralWind_toGridWind (H := H)
    (U := fun m => zonalWind m a (ζ m) (δ m)) a (im_zonalWind a hζ0) hL hm
  have eV {m : ℕ} (hm : m ≤ N) := toSpectralWind_toGridWind (H := H)
    (U := fun m => meridionalWind m a (ζ m) (δ m)) a (im_meridionalWind a hδ0) hL hm
  intro u v ζ' δ'
  constructor <;> refine toGridWind_congr fun m n hm hn => ?_ <;> simp only [ζ', δ', u, v, eU hm, eV hm]
  · exact zonalWind_back ha hN (hζ m) (hδ m) hn
  · exact meridionalWind_back ha hN (hζ m) (hδ m) hn

end Bjerknes.Spectral

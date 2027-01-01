module

public import Bjerknes.Spectral.LegendreSlope
public import Bjerknes.Spectral.LegendreTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Wind, vorticity and divergence

OpenIFS keeps vorticity and divergence in spectral space and wind on the grid. For one zonal wavenumber `m`, `VDTUV`
computes the coefficients of the wind times `a cos θ`, with `θ` the latitude, `FSC` and `LDFOU2` divide by `a cos θ` on the grid, and `UVTVD`
computes vorticity and divergence from the coefficients. (`contrib/ectrans/src/trans/internal/`, CY48R1.1.)

* `synthesis_northSouthDerivative_eq`: `SPNSDE` gives the derivative in the north-south direction.
* `synthesis_zonalWind_eq`, `synthesis_meridionalWind_eq`: the wind of `VDTUV` is that of the stream function and the
  velocity potential.
* `vorticity_windOnGrid`, `divergence_windOnGrid`: **from vorticity and divergence to wind on the grid and back gives
  the same coefficients**, if all rows are used and there are more than `N`. The global means
  come back as zero, and `UPDSP` also sets them to zero. On a sphere they are zero.

* `zonalWind_back`, `meridionalWind_back`: so a wind made by `VDTUV` also comes back.

The wind divided by `a cos θ` is in general not a polynomial in the sine of latitude, so this does not follow from the
same result for scalar fields. The products that the quadrature sums are polynomials.

Everything is in exact arithmetic. The Fourier transform between the two scalings is not included here.
-/

@[expose] public section

namespace Bjerknes.Spectral

open Finset Complex

variable {m N H : ℕ}

/-! ### The derivative in the north-south direction -/

/-- `PNSD` of `SPNSDE`. -/
noncomputable def northSouthDerivative (m : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  -(((n - 1) * epsilon m n : ℝ) * x (n - 1)) + ((n + 2) * epsilon m (n + 1) : ℝ) * x (n + 1)

theorem legendreSlope_of_lt {n : ℕ} (h : n < m) (μ : ℝ) : legendreSlope m n μ = 0 := by
  rw [legendreSlope, legendre_of_lt (show n - 1 < m by omega)]
  rcases eq_or_ne (n + 1) m with e | e
  · simp [e]
  · simp [legendre_of_lt (show n + 1 < m by omega)]

private theorem sum_Icc_eq_range {f : ℕ → ℂ} (h : ∀ n < m, f n = 0) : ∑ n ∈ Icc m N, f n = ∑ n ∈ range (N + 1), f n := by
  refine sum_subset (fun n hn => ?_) fun n hn hn' => h n ?_ <;> simp only [Finset.mem_Icc, Finset.mem_range] at * <;> omega

/-- The coefficients of `SPNSDE` up to `N + 1` give the sum of the slopes. -/
theorem synthesis_northSouthDerivative {x : ℕ → ℂ} (hx : ∀ n, N < n → x n = 0) (μ : ℝ) :
    synthesis m (N + 1) (northSouthDerivative m x) μ = ∑ n ∈ Icc m N, (legendreSlope m n μ : ℂ) * x n := by
  rw [synthesis, sum_Icc_eq_range fun n hn => by rw [legendre_of_lt hn]; simp,
    sum_Icc_eq_range fun n hn => by rw [legendreSlope_of_lt hn]; simp]
  let f (n : ℕ) : ℂ := ((n + 1) * epsilon m n * legendre m (n - 1) μ : ℝ) * x n
  let g (n : ℕ) : ℂ := (n * epsilon m (n + 1) * legendre m (n + 1) μ : ℝ) * x n
  have hf0 : f 0 = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [f]
    · simp [f, legendre_of_lt hm]
  have h₁ : ∑ n ∈ range (N + 1 + 1), f (n + 1) = ∑ n ∈ range (N + 1), f n := by
    have := sum_range_succ' f (N + 1 + 1)
    rw [hf0, add_zero, sum_range_succ, sum_range_succ] at this
    rw [← this]
    simp [f, hx]
  have h₂ : ∑ n ∈ range (N + 1 + 1), ((legendre m n μ * ((n - 1) * epsilon m n) : ℝ) : ℂ) * x (n - 1)
      = ∑ n ∈ range (N + 1), g n := by
    rw [sum_range_succ']
    have : ((legendre m 0 μ * (((0 : ℕ) - 1) * epsilon m 0) : ℝ) : ℂ) * x (0 - 1) = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [legendre_of_lt hm]
    rw [this, add_zero]
    refine sum_congr rfl fun n _ => ?_
    simp only [g, Nat.add_sub_cancel]
    push_cast
    ring
  calc _ = ∑ n ∈ range (N + 1 + 1), f (n + 1)
        - ∑ n ∈ range (N + 1 + 1), ((legendre m n μ * ((n - 1) * epsilon m n) : ℝ) : ℂ) * x (n - 1) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun n _ => ?_
        simp only [f, northSouthDerivative, Nat.add_sub_cancel]
        push_cast
        ring
    _ = _ := by
        rw [h₁, h₂, ← sum_sub_distrib]
        refine sum_congr rfl fun n _ => ?_
        simp only [f, g, legendreSlope]
        push_cast
        ring

/-- **`SPNSDE` gives the derivative** with respect to the sine of latitude `μ`, times `1 - μ ^ 2`. -/
theorem synthesis_northSouthDerivative_eq {x : ℕ → ℂ} (hx : ∀ n, N < n → x n = 0) {μ : ℝ} (hμ : μ ^ 2 < 1) :
    synthesis m (N + 1) (northSouthDerivative m x) μ = (1 - μ ^ 2 : ℝ) * deriv (synthesis m N x) μ := by
  have h : HasDerivAt (synthesis m N x) (∑ n ∈ Icc m N, ((legendreSlope m n μ / (1 - μ ^ 2) : ℝ) : ℂ) * x n) μ :=
    HasDerivAt.fun_sum fun n _ => ((hasDerivAt_legendre m n hμ).ofReal_comp).mul_const (x n)
  have h0 : ((1 - μ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  rw [synthesis_northSouthDerivative hx, h.deriv, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [ofReal_div]
  field_simp

/-! ### From vorticity and divergence to wind -/

/-- `RLAPIN`: the inverse of the Laplace operator on a sphere of radius `a`. It is zero for `n = 0`. -/
noncomputable def inverseLaplacian (a : ℝ) (n : ℕ) : ℝ := -(a ^ 2 / (n * (n + 1)))

/-- `PU` of `VDTUV`, from the coefficients of vorticity and divergence. -/
noncomputable def zonalWind (m : ℕ) (a : ℝ) (ζ δ : ℕ → ℂ) (n : ℕ) : ℂ :=
  m * I * (inverseLaplacian a n * δ n) + ((n - 1) * epsilon m n : ℝ) * (inverseLaplacian a (n - 1) * ζ (n - 1))
    - ((n + 2) * epsilon m (n + 1) : ℝ) * (inverseLaplacian a (n + 1) * ζ (n + 1))

/-- `PV` of `VDTUV`. -/
noncomputable def meridionalWind (m : ℕ) (a : ℝ) (ζ δ : ℕ → ℂ) (n : ℕ) : ℂ :=
  m * I * (inverseLaplacian a n * ζ n) - ((n - 1) * epsilon m n : ℝ) * (inverseLaplacian a (n - 1) * δ (n - 1))
    + ((n + 2) * epsilon m (n + 1) : ℝ) * (inverseLaplacian a (n + 1) * δ (n + 1))

/-- `RACTHE`, in row `j`. -/
noncomputable def inverseCosine (a : ℝ) (j : Fin N) : ℝ := 1 / √(1 - latitude N j ^ 2) / a

/-- The wind on the grid: the transform, and the scaling in `FSC`. -/
noncomputable def windOnGrid (m N H : ℕ) (a : ℝ) (U : ℕ → ℂ) (j : Fin (H + H)) : ℂ :=
  synthesis m (N + 1) U (latitude (H + H) j) * inverseCosine a j

/-! ### From wind to vorticity and divergence -/

/-- The coefficients of the wind on the grid, scaled again in `LDFOU2`. The program scales the symmetric and
antisymmetric parts, which is the same because `RACTHE` is symmetric about the equator. -/
noncomputable def windCoefficients (m H : ℕ) (a : ℝ) (u : Fin (H + H) → ℂ) : ℕ → ℂ :=
  analysis m H H fun j => u j * inverseCosine a j

/-- `PVOR` of `UVTVD`. -/
noncomputable def vorticity (m : ℕ) (U V : ℕ → ℂ) (n : ℕ) : ℂ :=
  m * I * V n - (n * epsilon m (n + 1) : ℝ) * U (n + 1) + ((n + 1) * epsilon m n : ℝ) * U (n - 1)

/-- `PDIV` of `UVTVD`. -/
noncomputable def divergence (m : ℕ) (U V : ℕ → ℂ) (n : ℕ) : ℂ :=
  m * I * U n + (n * epsilon m (n + 1) : ℝ) * V (n + 1) - ((n + 1) * epsilon m n : ℝ) * V (n - 1)

/-! ### There and back -/

private theorem sum_wind (hN : N < H + H) (ψ χ : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc m N) :
    ∑ j, (latitudeWeight (H + H) j : ℂ) / (1 - latitude (H + H) j ^ 2 : ℝ)
      * (m * I * legendre m n (latitude (H + H) j)
          * (m * I * (∑ k ∈ Icc m N, (legendre m k (latitude (H + H) j) : ℂ) * ψ k)
            + ∑ k ∈ Icc m N, (legendreSlope m k (latitude (H + H) j) : ℂ) * χ k)
        + legendreSlope m n (latitude (H + H) j)
          * (m * I * (∑ k ∈ Icc m N, (legendre m k (latitude (H + H) j) : ℂ) * χ k)
            - ∑ k ∈ Icc m N, (legendreSlope m k (latitude (H + H) j) : ℂ) * ψ k))
      = -(n * (n + 1) * ψ n) := by
  have hn' := Finset.mem_Icc.1 hn
  have A (k : ℕ) (hk : k ∈ Icc m N) := congrArg ((↑) : ℝ → ℂ) (sum_legendreSlope_mul_add (N := H + H)
    (Finset.mem_Icc.1 hk).1 hn'.1 (by have := (Finset.mem_Icc.1 hk).2; omega))
  have B (k : ℕ) (hk : k ∈ Icc m N) := congrArg ((↑) : ℝ → ℂ) (sum_legendreSlope_add (N := H + H)
    (Finset.mem_Icc.1 hk).1 hn'.1 (by have := (Finset.mem_Icc.1 hk).2; omega))
  calc _ = ∑ k ∈ Icc m N, (-(ψ k) * ((∑ j, latitudeWeight (H + H) j * ((m ^ 2 * (legendre m k (latitude (H + H) j)
          * legendre m n (latitude (H + H) j)) + legendreSlope m k (latitude (H + H) j)
          * legendreSlope m n (latitude (H + H) j)) / (1 - latitude (H + H) j ^ 2)) : ℝ) : ℂ)
        + I * χ k * ((m * ∑ j, latitudeWeight (H + H) j * ((legendreSlope m k (latitude (H + H) j)
          * legendre m n (latitude (H + H) j) + legendre m k (latitude (H + H) j)
          * legendreSlope m n (latitude (H + H) j)) / (1 - latitude (H + H) j ^ 2)) : ℝ) : ℂ)) := by
        push_cast
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        linear_combination (latitudeWeight (H + H) j : ℂ) / (1 - (latitude (H + H) j : ℂ) ^ 2) * m ^ 2
          * legendre m n (latitude (H + H) j) * legendre m k (latitude (H + H) j) * ψ k * I_sq
    _ = ∑ k ∈ Icc m N, if k = n then -(n * (n + 1) * ψ n) else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [A k hk, B k hk]
        split_ifs with h
        · subst h; push_cast; ring
        · simp
    _ = _ := by rw [sum_ite_eq', ite_eq_left hn]

theorem synthesis_zonalWind (a : ℝ) {ζ δ : ℕ → ℂ} (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0) (μ : ℝ) :
    synthesis m (N + 1) (zonalWind m a ζ δ) μ
      = m * I * synthesis m N (fun n => inverseLaplacian a n * δ n) μ
        - ∑ n ∈ Icc m N, (legendreSlope m n μ : ℂ) * (inverseLaplacian a n * ζ n) := by
  rw [← synthesis_northSouthDerivative (x := fun n => inverseLaplacian a n * ζ n) fun n hn => by rw [hζ n hn, mul_zero]]
  have h : synthesis m N (fun n => inverseLaplacian a n * δ n) μ
      = synthesis m (N + 1) (fun n => inverseLaplacian a n * δ n) μ := by
    refine sum_subset (Icc_subset_Icc_right (by omega)) fun n hn hn' => ?_
    beta_reduce
    rw [hδ n (by simp only [Finset.mem_Icc] at hn hn'; omega), mul_zero, mul_zero]
  rw [h, synthesis, synthesis, synthesis, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [zonalWind, northSouthDerivative]
  ring

/-- **The zonal wind.** With stream function `ψ` and velocity potential `χ` this is `∂χ/∂λ - (1 - μ ^ 2) ∂ψ/∂μ`, the
wind times `a cos θ`. The coefficients of `ψ` and `χ` are those of vorticity and divergence times `RLAPIN`. -/
theorem synthesis_zonalWind_eq (a : ℝ) {ζ δ : ℕ → ℂ} (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0) {μ : ℝ}
    (hμ : μ ^ 2 < 1) : synthesis m (N + 1) (zonalWind m a ζ δ) μ
      = m * I * synthesis m N (fun n => inverseLaplacian a n * δ n) μ
        - (1 - μ ^ 2 : ℝ) * deriv (synthesis m N fun n => inverseLaplacian a n * ζ n) μ := by
  have h : ∀ n, N < n → (inverseLaplacian a n * ζ n : ℂ) = 0 := fun n hn => by rw [hζ n hn, mul_zero]
  rw [synthesis_zonalWind a hζ hδ, ← synthesis_northSouthDerivative_eq h hμ, synthesis_northSouthDerivative h]

theorem meridionalWind_eq (a : ℝ) (ζ δ : ℕ → ℂ) : meridionalWind m a ζ δ = zonalWind m a (-δ) ζ := by
  funext n
  simp only [meridionalWind, zonalWind, Pi.neg_apply]
  ring

/-- **The meridional wind**: `∂ψ/∂λ + (1 - μ ^ 2) ∂χ/∂μ`. -/
theorem synthesis_meridionalWind_eq (a : ℝ) {ζ δ : ℕ → ℂ} (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0)
    {μ : ℝ} (hμ : μ ^ 2 < 1) : synthesis m (N + 1) (meridionalWind m a ζ δ) μ
      = m * I * synthesis m N (fun n => inverseLaplacian a n * ζ n) μ
        + (1 - μ ^ 2 : ℝ) * deriv (synthesis m N fun n => inverseLaplacian a n * δ n) μ := by
  have h : ∀ n, N < n → (inverseLaplacian a n * δ n : ℂ) = 0 := fun n hn => by rw [hδ n hn, mul_zero]
  rw [meridionalWind_eq, synthesis_zonalWind a (fun n hn => by rw [Pi.neg_apply, hδ n hn, neg_zero]) hζ,
    ← synthesis_northSouthDerivative_eq h hμ, synthesis_northSouthDerivative h]
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, sub_neg_eq_add]

theorem divergence_eq (U V : ℕ → ℂ) : divergence m U V = vorticity m (-V) U := by
  funext n
  simp only [divergence, vorticity, Pi.neg_apply]
  ring

private theorem vorticity_windCoefficients (a : ℝ) (u v : ℝ → ℂ) (n : ℕ) :
    vorticity m (windCoefficients m H a fun j => u (latitude (H + H) j) * inverseCosine a j)
      (windCoefficients m H a fun j => v (latitude (H + H) j) * inverseCosine a j) n
      = (1 / a ^ 2 : ℝ) * ∑ j, (latitudeWeight (H + H) j : ℂ) / (1 - latitude (H + H) j ^ 2 : ℝ)
        * (m * I * legendre m n (latitude (H + H) j) * v (latitude (H + H) j)
          + legendreSlope m n (latitude (H + H) j) * u (latitude (H + H) j)) := by
  simp only [vorticity, windCoefficients, analysis, rows_self, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj := one_sub_latitude_sq_pos j
  have e : (inverseCosine a j : ℂ) * inverseCosine a j = (1 / a ^ 2 : ℝ) * (1 / (1 - latitude (H + H) j ^ 2) : ℝ) := by
    rw [← ofReal_mul, ← ofReal_mul]
    congr 1
    rw [inverseCosine, div_div, div_mul_div_comm, mul_mul_mul_comm, Real.mul_self_sqrt hj.le]
    field_simp
  rw [legendreSlope]
  push_cast at e ⊢
  linear_combination (latitudeWeight (H + H) j : ℂ) * (m * I * legendre m n (latitude (H + H) j)
    * v (latitude (H + H) j) + ((n + 1) * epsilon m n * legendre m (n - 1) (latitude (H + H) j)
      - n * epsilon m (n + 1) * legendre m (n + 1) (latitude (H + H) j)) * u (latitude (H + H) j)) * e

variable {a : ℝ} {ζ δ : ℕ → ℂ}

/-- **Vorticity comes back.** -/
theorem vorticity_windOnGrid (ha : a ≠ 0) (hN : N < H + H) (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0)
    {n : ℕ} (hn : n ∈ Icc m N) :
    vorticity m (windCoefficients m H a (windOnGrid m N H a (zonalWind m a ζ δ)))
      (windCoefficients m H a (windOnGrid m N H a (meridionalWind m a ζ δ))) n = if n = 0 then 0 else ζ n := by
  have hδ' : ∀ n, N < n → (-δ) n = 0 := fun n hn => by rw [Pi.neg_apply, hδ n hn, neg_zero]
  have h := sum_wind hN (fun n => inverseLaplacian a n * ζ n) (fun n => inverseLaplacian a n * δ n) hn
  refine (vorticity_windCoefficients a (synthesis m (N + 1) (zonalWind m a ζ δ))
    (synthesis m (N + 1) (meridionalWind m a ζ δ)) n).trans ?_
  simp only [meridionalWind_eq, synthesis_zonalWind a hζ hδ, synthesis_zonalWind a hδ' hζ, Pi.neg_apply, mul_neg,
    sum_neg_distrib, sub_neg_eq_add]
  simp only [synthesis]
  rw [h]
  split_ifs with h0
  · simp [h0]
  · have h1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h3 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
    rw [inverseLaplacian]
    push_cast
    field_simp

/-- **Divergence comes back.** -/
theorem divergence_windOnGrid (ha : a ≠ 0) (hN : N < H + H) (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0)
    {n : ℕ} (hn : n ∈ Icc m N) :
    divergence m (windCoefficients m H a (windOnGrid m N H a (zonalWind m a ζ δ)))
      (windCoefficients m H a (windOnGrid m N H a (meridionalWind m a ζ δ))) n = if n = 0 then 0 else δ n := by
  have hζ' : ∀ n, N < n → (-ζ) n = 0 := fun n hn => by rw [Pi.neg_apply, hζ n hn, neg_zero]
  rw [← vorticity_windOnGrid ha hN hδ hζ' hn, divergence_eq, meridionalWind_eq, meridionalWind_eq, neg_neg]
  congr 1
  funext k
  have : zonalWind m a δ (-ζ) = -zonalWind m a (-δ) ζ := by
    funext k
    simp only [zonalWind, Pi.neg_apply]
    ring
  simp [this, windCoefficients, analysis, windOnGrid, synthesis]

/-- The wind uses only coefficients with `m ≤ n`, and not the global means. -/
theorem zonalWind_congr {ζ' δ' : ℕ → ℂ} (h₁ : ∀ n, m ≤ n → n ≠ 0 → ζ' n = ζ n)
    (h₂ : ∀ n, m ≤ n → n ≠ 0 → δ' n = δ n) {n : ℕ} (hn : m ≤ n) : zonalWind m a ζ' δ' n = zonalWind m a ζ δ n := by
  have key (f g : ℕ → ℂ) (h : ∀ n, m ≤ n → n ≠ 0 → f n = g n) (k : ℕ) (hk : m ≤ k) :
      (inverseLaplacian a k * f k : ℂ) = inverseLaplacian a k * g k := by
    rcases eq_or_ne k 0 with rfl | h0
    · simp [inverseLaplacian]
    · rw [h k hk h0]
  rw [zonalWind, zonalWind, key _ _ h₂ n hn, key _ _ h₁ (n + 1) (by omega)]
  rcases hn.eq_or_lt with rfl | hlt
  · simp
  · rw [key _ _ h₁ (n - 1) (by omega)]

/-- **A zonal wind made by `VDTUV` comes back.** Vorticity and divergence are kept up to `N`. -/
theorem zonalWind_back (ha : a ≠ 0) (hN : N < H + H) (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0)
    {n : ℕ} (hn : m ≤ n) :
    let U := windCoefficients m H a (windOnGrid m N H a (zonalWind m a ζ δ))
    let V := windCoefficients m H a (windOnGrid m N H a (meridionalWind m a ζ δ))
    zonalWind m a (fun k => if k ≤ N then vorticity m U V k else 0) (fun k => if k ≤ N then divergence m U V k else 0) n
      = zonalWind m a ζ δ n := by
  intro U V
  refine zonalWind_congr (fun k hk h0 => ?_) (fun k hk h0 => ?_) hn <;> split_ifs with h
  · exact (vorticity_windOnGrid ha hN hζ hδ (Finset.mem_Icc.2 ⟨hk, h⟩)).trans (ite_eq_right h0)
  · exact (hζ k (by omega)).symm
  · exact (divergence_windOnGrid ha hN hζ hδ (Finset.mem_Icc.2 ⟨hk, h⟩)).trans (ite_eq_right h0)
  · exact (hδ k (by omega)).symm

/-- **A meridional wind made by `VDTUV` comes back.** -/
theorem meridionalWind_back (ha : a ≠ 0) (hN : N < H + H) (hζ : ∀ n, N < n → ζ n = 0) (hδ : ∀ n, N < n → δ n = 0)
    {n : ℕ} (hn : m ≤ n) :
    let U := windCoefficients m H a (windOnGrid m N H a (zonalWind m a ζ δ))
    let V := windCoefficients m H a (windOnGrid m N H a (meridionalWind m a ζ δ))
    meridionalWind m a (fun k => if k ≤ N then vorticity m U V k else 0)
      (fun k => if k ≤ N then divergence m U V k else 0) n = meridionalWind m a ζ δ n := by
  intro U V
  rw [meridionalWind_eq, meridionalWind_eq]
  refine zonalWind_congr (fun k hk h0 => ?_) (fun k hk h0 => ?_) hn <;> try rw [Pi.neg_apply, Pi.neg_apply]
  all_goals split_ifs with h
  · exact congrArg Neg.neg ((divergence_windOnGrid ha hN hζ hδ (Finset.mem_Icc.2 ⟨hk, h⟩)).trans (ite_eq_right h0))
  · rw [hδ k (by omega)]
  · exact (vorticity_windOnGrid ha hN hζ hδ (Finset.mem_Icc.2 ⟨hk, h⟩)).trans (ite_eq_right h0)
  · exact (hζ k (by omega)).symm

end Bjerknes.Spectral

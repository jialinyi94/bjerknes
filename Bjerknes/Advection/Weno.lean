module

public import Bjerknes.Advection.VerticalWeights
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Vertical interpolation of temperature and water vapour

`LAITRI_WENO` uses six levels (`arpifs/interpol/`, CY48R1.1). It forms the cubic values from the central, the lower and
the upper four of them, and takes a weighted mean. The weights are fixed functions of the position, divided by a power
of a number that measures how much the four values vary, so that a part with a jump counts less. This is the WENO scheme
(weighted essentially non-oscillatory).

By default the power is zero (`WENO_ALPHA_T` in `sudyn.F90`, `WENO_ALPHA` in `sudefo_gflattr.F90`), except at the
uppermost arrival levels, where it is two (`RALPHA_TOP`; the number of levels is `NLEV_ZALPHA`, 14 of 137).

Without limiter and filter:
* `weno_zero`: with power zero the result is **the value of the polynomial of degree five through all six points**.
* `weno_small`: so it is with any power if the values vary so little that the lower bound of the denominator applies.
* `weno_eval`, `full56_eval`: with any power, cubic polynomials in the vertical are reproduced.
* `full48_eval`: near the top and the bottom the program uses four levels, and linear fields are reproduced.

With them:
* `weno_mem`: the result lies between the smallest and the largest of the three cubic or filtered values.
* `weno_filter_linear`: with the filter for temperature, linear fields are reproduced.
* `full56_limit_mem`, `full48_limit_mem`: with both limiters, which water vapour has, **no new extremes** appear.
  Temperature has only the horizontal one.
-/

@[expose] public section

namespace Bjerknes.Advection

open Polynomial Finset

section Definitions

variable {K : Type*} [Field K] [LinearOrder K]

/-- `PCW`, with the factors `GAMMA_WENO`, for the central, the lower and the upper four of six levels. -/
def optimalWeight (x : Fin 6 → K) (t : K) : Fin 3 → K :=
  ![(1 - (x 1 - x 4) * (x 1 - x 5) / ((x 0 - x 4) * (x 0 - x 5))) / ((x 1 - x 0) * (x 1 - x 5))
      * (t - x 0) * (t - x 5),
    1 / ((x 0 - x 5) * (x 1 - x 5)) * (t - x 0) * (t - x 1),
    1 / ((x 0 - x 4) * (x 0 - x 5)) * (t - x 4) * (t - x 5)]

/-- The first of the four levels of each part: central, lower, upper. -/
def start : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Four of six values, from `start k` on. -/
def part (k : Fin 3) (f : Fin 6 → K) (i : Fin 4) : K := f ⟨start k + i, by omega⟩

/-- `ZBETA` with `NEDER = 5`: a measure of how much four values vary. -/
def roughness (f : Fin 4 → K) : K :=
  11 / 6 * f 3 * f 3 + 73 / 6 * f 2 * f 2 + 73 / 6 * f 1 * f 1 + 11 / 6 * f 0 * f 0 - 26 / 3 * f 3 * f 2
    + 7 * f 3 * f 1 - 2 * f 3 * f 0 - 68 / 3 * f 2 * f 1 + 7 * f 2 * f 0 - 26 / 3 * f 1 * f 0

/-- The weight of each part before division by their sum. The lower bound `low` of the denominator is 100 times the
machine epsilon (`ZEPS_MAX`): `100 / 2 ^ 52` in double and `100 / 2 ^ 23` in single precision. The power is a natural
number here and a real number in the program; the defaults are 0 and 2. The program also keeps the sign of the
denominator, which is positive (`roughness_nonneg`). -/
def rawWeight (low : K) (c : Fin 3 → K) (α : ℕ) (z : Fin 6 → K) (k : Fin 3) : K :=
  c k / max ((roughness (part k z) + 1 / 10 ^ 6) ^ α) low

/-- The vertical step of `LAITRI_WENO`: a weighted mean of three values, each from four levels. -/
def weno (low : K) (c : Fin 3 → K) (α : ℕ) (w : Fin 3 → Fin 3 → K) (z : Fin 6 → K) : K :=
  let r := rawWeight low c α z
  let p := fun k => weightedValue (w k) (part k z)
  r 0 / (r 0 + r 1 + r 2) * (p 0 - p 2) + r 1 / (r 0 + r 1 + r 2) * (p 1 - p 2) + p 2

/-- The cubic weights on the three parts. -/
def partWeights (x : Fin 6 → K) (t : K) (k : Fin 3) : Fin 3 → K := cubicWeight (part k x) t

/-- `LAITRI_WENO`, with the level as the first index, where six levels exist: 56 points. `KQM = 1` has only the limiter
`qh` and `KQM = 2` both. -/
def full56 (low : K) (qh qv : K → K → K → K) (w : HorizontalWeights K) (c : Fin 3 → K) (α : ℕ)
    (v : Fin 3 → Fin 3 → K) (f : Fin 6 → Fin 4 → Fin 4 → K) : K :=
  let z₂ := horizontal qh w (f 2)
  let z₃ := horizontal qh w (f 3)
  qv z₂ z₃ (weno low c α v ![bilinear w (f 0), horizontal unlimited w (f 1), z₂, z₃, horizontal unlimited w (f 4),
    bilinear w (f 5)])

/-- `LAITRI_WENO` near the top and the bottom, where six levels do not exist: four levels with 12 points each. The
weights `v` are those of `verticalWeight`, for temperature with the filter where four levels exist. -/
def full48 (qh qv : K → K → K → K) (w : HorizontalWeights K) (v : Fin 3 → K) (f : Fin 4 → Fin 4 → Fin 4 → K) : K :=
  let z₁ := horizontal qh w (f 1)
  let z₂ := horizontal qh w (f 2)
  qv z₁ z₂ (weightedValue v ![horizontal unlimited w (f 0), z₁, z₂, horizontal unlimited w (f 3)])

end Definitions

private theorem roughness_eq (f : Fin 4 → ℝ) : roughness f
    = 11 / 6 * ((f 1 - f 0) - 15 / 11 * (f 2 - f 1) + 6 / 11 * (f 3 - f 2)) ^ 2
      + 127 / 66 * ((f 2 - f 1) - 75 / 127 * (f 3 - f 2)) ^ 2 + 235 / 381 * (f 3 - f 2) ^ 2 := by
  rw [roughness]
  ring

theorem roughness_nonneg (f : Fin 4 → ℝ) : 0 ≤ roughness f := by
  rw [roughness_eq]
  positivity

variable {x : Fin 6 → ℝ} {t : ℝ}

theorem sum_optimalWeight (hx : Function.Injective x) (t : ℝ) : ∑ k, optimalWeight x t k = 1 := by
  have h (i j : Fin 6) (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  have h04 := h 0 4 (by decide); have h05 := h 0 5 (by decide); have h10 := h 1 0 (by decide)
  have h15 := h 1 5 (by decide)
  rw [Fin.sum_univ_three]
  simp only [optimalWeight, Matrix.cons_val]
  field_simp
  ring

/-- Between the two middle levels the fixed weights are not negative. -/
theorem optimalWeight_nonneg (hx : StrictMono x) (h2 : x 2 ≤ t) (h3 : t ≤ x 3) (k : Fin 3) :
    0 ≤ optimalWeight x t k := by
  have h01 : x 0 < x 1 := hx (by decide)
  have h12 : x 1 < x 2 := hx (by decide)
  have h34 : x 3 < x 4 := hx (by decide)
  have h45 : x 4 < x 5 := hx (by decide)
  have h13 : x 1 < x 3 := hx (by decide)
  fin_cases k
  · have num : 0 ≤ 1 - (x 1 - x 4) * (x 1 - x 5) / ((x 0 - x 4) * (x 0 - x 5)) := by
      rw [sub_nonneg, div_le_one (mul_pos_of_neg_of_neg (by linarith) (by linarith))]
      nlinarith
    have den : (x 1 - x 0) * (x 1 - x 5) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos num den.le) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.2 (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le)
      (by linarith)) (by linarith)
  · rw [show optimalWeight x t ⟨2, by norm_num⟩ = 1 / ((x 0 - x 4) * (x 0 - x 5)) * ((t - x 4) * (t - x 5)) from
      mul_assoc _ _ _]
    exact mul_nonneg (one_div_nonneg.2 (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

private theorem rawWeight_nonneg {low : ℝ} (hl : 0 < low) {c : Fin 3 → ℝ} (hc : ∀ k, 0 ≤ c k) (α : ℕ)
    (z : Fin 6 → ℝ) (k : Fin 3) :
    0 ≤ rawWeight low c α z k :=
  div_nonneg (hc k) (hl.le.trans (le_max_right _ _))

private theorem sum_rawWeight_pos {low : ℝ} (hl : 0 < low) {c : Fin 3 → ℝ} (hc : ∀ k, 0 ≤ c k)
    (h1 : ∑ k, c k = 1) (α : ℕ) (z : Fin 6 → ℝ) :
    0 < rawWeight low c α z 0 + rawWeight low c α z 1 + rawWeight low c α z 2 := by
  have pos (k : Fin 3) (h : 0 < c k) : 0 < rawWeight low c α z k :=
    div_pos h (hl.trans_le (le_max_right _ _))
  have n := rawWeight_nonneg hl hc α z
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, 0 < c k := Finset.exists_lt_of_sum_lt (by simp [h1])
  have hk := pos k hk
  have n0 := n 0; have n1 := n 1; have n2 := n 2
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk <;> linarith

/-- **For every exponent the result lies between the smallest and the largest of the three cubic values.** -/
theorem weno_mem {low : ℝ} (hl : 0 < low) {c : Fin 3 → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : ∑ k, c k = 1)
    (α : ℕ) (w : Fin 3 → Fin 3 → ℝ) (z : Fin 6 → ℝ) {lo hi : ℝ}
    (h : ∀ k, weightedValue (w k) (part k z) ∈ Set.Icc lo hi) :
    weno low c α w z ∈ Set.Icc lo hi := by
  have s := sum_rawWeight_pos hl hc h1 α z
  have n := rawWeight_nonneg hl hc α z
  have e : weno low c α w z = (rawWeight low c α z 0 * weightedValue (w 0) (part 0 z)
      + rawWeight low c α z 1 * weightedValue (w 1) (part 1 z) + rawWeight low c α z 2 * weightedValue (w 2) (part 2 z))
      / (rawWeight low c α z 0 + rawWeight low c α z 1 + rawWeight low c α z 2) := by
    rw [weno]
    field_simp
    ring
  rw [e, Set.mem_Icc, le_div_iff₀ s, div_le_iff₀ s]
  have a (k : Fin 3) := mul_le_mul_of_nonneg_left (h k).1 (n k)
  have b (k : Fin 3) := mul_le_mul_of_nonneg_left (h k).2 (n k)
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have b0 := b 0; have b1 := b 1; have b2 := b 2
  constructor <;> linarith

theorem part_injective (hx : Function.Injective x) (k : Fin 3) : Function.Injective (part k x) := fun i j h => by
  have := Fin.mk.inj_iff.1 (hx h)
  omega

/-- If the three cubic values agree, this is the result. -/
private theorem weno_eq {low : ℝ} (hl : 0 < low) (hx : StrictMono x) (h2 : x 2 ≤ t) (h3 : t ≤ x 3)
    (α : ℕ) {w : Fin 3 → Fin 3 → ℝ}
    {z : Fin 6 → ℝ} {v : ℝ} (h : ∀ k, weightedValue (w k) (part k z) = v) : weno low (optimalWeight x t) α w z = v := by
  have := weno_mem hl (optimalWeight_nonneg hx h2 h3) (sum_optimalWeight hx.injective t) α w z (lo := v) (hi := v)
    fun k => by rw [h k]; exact ⟨le_rfl, le_rfl⟩
  exact le_antisymm this.2 this.1

/-- **Cubic polynomials are reproduced for every exponent.** -/
theorem weno_eval {low : ℝ} (hl : 0 < low) (hx : StrictMono x) (h2 : x 2 ≤ t) (h3 : t ≤ x 3)
    (α : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    weno low (optimalWeight x t) α (partWeights x t) (fun i => p.eval (x i)) = p.eval t :=
  weno_eq hl hx h2 h3 α fun k => weightedValue_cubicWeight_eval (part_injective hx.injective k) t hp

/-- **With the filter for temperature, linear fields are reproduced.** The strength `e` can differ between the parts. -/
theorem weno_filter_linear {low : ℝ} (hl : 0 < low) (hx : StrictMono x) (h2 : x 2 ≤ t) (h3 : t ≤ x 3)
    (α : ℕ) (e : Fin 3 → ℝ) (a b : ℝ) :
    weno low (optimalWeight x t) α (fun k => filterWeights (part k x) (e k) (partWeights x t k)) (fun i => a + b * x i)
      = a + b * t := by
  refine weno_eq hl hx h2 h3 α fun k => ?_
  have inj := part_injective hx.injective k
  have h := weightedValue_cubicWeight_eval inj t (p := C a + C b * X) (by compute_degree!)
  simp only [eval_add, eval_mul, eval_C, eval_X] at h
  rw [weightedValue_filterWeights inj]
  exact (congrArg (weightedValue _) (smooth_linear inj (e k) a b)).trans h

/-- At a level outside a part, the fixed weight of this part is zero. -/
private theorem optimalWeight_node (hx : Function.Injective x) (f : Fin 6 → ℝ) (j : Fin 6) (k : Fin 3) :
    optimalWeight x (x j) k * (Lagrange.interpolate univ (part k x) (part k f)).eval (x j)
      = optimalWeight x (x j) k * f j := by
  by_cases h : ∃ i : Fin 4, (⟨start k + i, by omega⟩ : Fin 6) = j
  · obtain ⟨i, rfl⟩ := h
    congr 1
    exact Lagrange.eval_interpolate_at_node (v := part k x) (part k f) (part_injective hx k).injOn (mem_univ i)
  · have : optimalWeight x (x j) k = 0 := by
      fin_cases k <;> fin_cases j <;> first | exact absurd (by decide) h | simp [optimalWeight]
    rw [this, zero_mul, zero_mul]

/-- If the denominators agree, they cancel. -/
private theorem weno_const (hx : Function.Injective x) (t : ℝ) {low m : ℝ} (hm : 0 < m) (α : ℕ) (f : Fin 6 → ℝ)
    (h : ∀ k, max ((roughness (part k f) + 1 / 10 ^ 6) ^ α) low = m) :
    weno low (optimalWeight x t) α (partWeights x t) f = (Lagrange.interpolate univ x f).eval t := by
  have sum := sum_optimalWeight hx t
  rw [Fin.sum_univ_three] at sum
  have total : rawWeight low (optimalWeight x t) α f 0 + rawWeight low (optimalWeight x t) α f 1
      + rawWeight low (optimalWeight x t) α f 2 = 1 / m := by
    simp only [rawWeight, h]
    rw [← add_div, ← add_div, sum]
  have raw (k : Fin 3) : rawWeight low (optimalWeight x t) α f k / (1 / m) = optimalWeight x t k := by
    rw [rawWeight, h]
    field_simp
  -- The weights as polynomials.
  obtain ⟨c, hc, deg⟩ : ∃ c : Fin 3 → ℝ[X], (∀ s k, (c k).eval s = optimalWeight x s k) ∧ ∀ k, (c k).natDegree ≤ 2 := by
    refine ⟨![C ((1 - (x 1 - x 4) * (x 1 - x 5) / ((x 0 - x 4) * (x 0 - x 5))) / ((x 1 - x 0) * (x 1 - x 5)))
        * (X - C (x 0)) * (X - C (x 5)), C (1 / ((x 0 - x 5) * (x 1 - x 5))) * (X - C (x 0)) * (X - C (x 1)),
        C (1 / ((x 0 - x 4) * (x 0 - x 5))) * (X - C (x 4)) * (X - C (x 5))], fun s k => ?_, fun k => ?_⟩
    · fin_cases k <;> simp [optimalWeight]
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> compute_degree
  let q := fun k => Lagrange.interpolate univ (part k x) (part k f)
  have unique : ∑ k, c k * q k = Lagrange.interpolate univ x f := by
    refine Lagrange.eq_interpolate_of_eval_eq f hx.injOn ?_ fun j _ => ?_
    · refine lt_of_le_of_lt (degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ (n := 5) fun k _ => ?_))
        (by rw [card_univ, Fintype.card_fin]; norm_num)
      have := Lagrange.degree_interpolate_le (r := part k f) (part_injective hx k).injOn (s := univ)
      exact (natDegree_mul_le.trans (add_le_add (deg k) (natDegree_le_of_degree_le this)))
    · have h := sum_optimalWeight hx (x j)
      simp only [← coe_evalRingHom, map_sum, map_mul]
      simp only [coe_evalRingHom, hc, q, optimalWeight_node hx]
      rw [← Finset.sum_mul, h, one_mul]
  have value := congrArg (eval t) unique
  simp only [← coe_evalRingHom, map_sum, map_mul] at value
  simp only [coe_evalRingHom, hc, Fin.sum_univ_three, q] at value
  rw [← value, weno]
  simp only [total, raw, partWeights, weightedValue_cubicWeight (part_injective hx _)]
  linear_combination (-(eval t (Lagrange.interpolate univ (part 2 x) (part 2 f)))) * sum

/-- **With power zero the result is the value of the polynomial of degree five through all six points.** -/
theorem weno_zero (hx : Function.Injective x) (t : ℝ) {low : ℝ} (hl : low ≤ 1) (f : Fin 6 → ℝ) :
    weno low (optimalWeight x t) 0 (partWeights x t) f = (Lagrange.interpolate univ x f).eval t :=
  weno_const hx t one_pos 0 f fun k => by rw [pow_zero, max_eq_left hl]

/-- **So it is with any power for values that vary little**, because then the lower bound of the
denominators applies. In single precision, with power two, `roughness` up to 0.003 is enough. -/
theorem weno_small (hx : Function.Injective x) (t : ℝ) {low : ℝ} (hl : 0 < low) (α : ℕ) {f : Fin 6 → ℝ}
    (h : ∀ k, (roughness (part k f) + 1 / 10 ^ 6) ^ α ≤ low) :
    weno low (optimalWeight x t) α (partWeights x t) f = (Lagrange.interpolate univ x f).eval t :=
  weno_const hx t hl α f fun k => max_eq_right (h k)

/-- **With both limiters no new extremes appear.** -/
theorem full56_limit_mem (low : ℝ) (w : HorizontalWeights ℝ) (c : Fin 3 → ℝ) (α : ℕ) (v : Fin 3 → Fin 3 → ℝ)
    {f : Fin 6 → Fin 4 → Fin 4 → ℝ} {lo hi : ℝ}
    (hf : ∀ k ∈ ({2, 3} : Set (Fin 6)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc lo hi) : full56 low limit limit w c α v f ∈ Set.Icc lo hi :=
  limit_mem (horizontal_limit_mem w (hf 2 (by simp))) (horizontal_limit_mem w (hf 3 (by simp))) _

/-- The same near the top and the bottom. -/
theorem full48_limit_mem (w : HorizontalWeights ℝ) (v : Fin 3 → ℝ) {f : Fin 4 → Fin 4 → Fin 4 → ℝ} {lo hi : ℝ}
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc lo hi) : full48 limit limit w v f ∈ Set.Icc lo hi :=
  limit_mem (horizontal_limit_mem w (hf 1 (by simp))) (horizontal_limit_mem w (hf 2 (by simp))) _

/-- **Without limiters and filter the 56-point interpolation reproduces** fields that are linear in
longitude and in latitude, with coefficients that are cubic in the vertical coordinate. -/
theorem full56_eval {low : ℝ} (hl : 0 < low) (hx : StrictMono x) (h2 : x 2 ≤ t) (h3 : t ≤ x 3)
    (α : ℕ) {lat west step : Fin 4 → ℝ} {θ l : ℝ}
    (hlat : Function.Injective lat) (hs : ∀ j, step j ≠ 0) {p q r s : ℝ[X]} (hp : p.natDegree ≤ 3)
    (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3) (hs' : s.natDegree ≤ 3) :
    full56 low unlimited unlimited (pointWeights lat west step θ l) (optimalWeight x t) α (partWeights x t)
      (fun k j i => p.eval (x k) + q.eval (x k) * lat j
        + (r.eval (x k) + s.eval (x k) * lat j) * (west j + ((i : ℕ) - 1) * step j))
      = p.eval t + q.eval t * θ + (r.eval t + s.eval t * θ) * l := by
  have deg : (p + q * C θ + (r + s * C θ) * C l).natDegree ≤ 3 :=
    natDegree_add_le_of_le (natDegree_add_le_of_le hp ((natDegree_mul_C_le _ _).trans hq))
      ((natDegree_mul_C_le _ _).trans (natDegree_add_le_of_le hr ((natDegree_mul_C_le _ _).trans hs')))
  have h := weno_eval hl hx h2 h3 α deg
  simp only [eval_add, eval_mul, eval_C] at h
  rw [← h, full56]
  simp only [unlimited, horizontal_bilinear hlat hs, bilinear_bilinear hlat hs]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- **Near the top and the bottom fields that are linear in each coordinate are reproduced**, without limiters and
filter. -/
theorem full48_eval {eta : ℕ → ℝ} (hη : Function.Injective eta) (n m : ℕ) (t : ℝ) {lat west step : Fin 4 → ℝ}
    {θ l : ℝ} (hlat : Function.Injective lat) (hs : ∀ j, step j ≠ 0) (a b : Fin 4 → ℝ) :
    full48 unlimited unlimited (pointWeights lat west step θ l) (verticalWeight n eta m t)
      (fun k j i => a 0 + b 0 * eta (m + k) + (a 1 + b 1 * eta (m + k)) * lat j
        + (a 2 + b 2 * eta (m + k) + (a 3 + b 3 * eta (m + k)) * lat j) * (west j + ((i : ℕ) - 1) * step j))
      = a 0 + b 0 * t + (a 1 + b 1 * t) * θ + (a 2 + b 2 * t + (a 3 + b 3 * t) * θ) * l := by
  have h := verticalWeight_linear hη n m t (a 0 + a 1 * θ + (a 2 + a 3 * θ) * l) (b 0 + b 1 * θ + (b 2 + b 3 * θ) * l)
  rw [full48]
  simp only [unlimited, horizontal_bilinear hlat hs]
  refine Eq.trans ?_ (h.trans (by ring))
  congr 1
  funext k
  fin_cases k <;> simp <;> ring

end Bjerknes.Advection

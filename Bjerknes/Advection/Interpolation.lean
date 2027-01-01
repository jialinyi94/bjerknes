module

public import Bjerknes.Advection.CubicWeights
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Interpolation in two and three directions, and its limiter

The semi-Lagrangian scheme interpolates from the points around the departure point: first along four rows, then across
the rows, then in the vertical. On the outer rows and levels it takes linear instead of cubic interpolation, so it uses
12 points on one level (`LAIDDI`) and 32 in three dimensions (`LAITRI`). (`arpifs/interpol/`, CY48R1.1.)

The limiter moves a result into the range of the two inner values from which it was made. It is optional, so the
definitions take it as a function: `limit`, or `unlimited`.

* `horizontal_limit_mem`, `full_limit_mem`: with the limiter **no new maximum or minimum appears**, for any weights. The
  result lies between the smallest and the largest value at the inner points. So a field that is not negative stays so.
* `limitInner_mem`: the same for the limiter of `LAITRIQM3D` with `KQM = 2`, which acts once at the end.
* `trilinear_mem`: the same for linear interpolation (`LAITLI`), without a limiter, at a point inside the grid box.
* `horizontal_eval`, `full_eval`: without the limiter, polynomials of low degree are reproduced.

Defaults, from `sudyn.F90`, `sudefo_gflattr.F90` and `sucslint.F90`: wind has the limiter in the horizontal only
(`LAITRI` with `KQM = 1`), so new extremes can appear; `BjerknesTest/Interpolation.lean` has an example. Surface
pressure is limited (`LAIDDI` with `KQM = 1`), and cloud, rain and snow have the limiter of `LAITRIQM3D`. Temperature and water
vapour take other weights in the vertical (`LAITRI_WENO`), which are not treated here.
-/

@[expose] public section

namespace Bjerknes.Advection

open Polynomial

/-- The limiter: the value in the range of `a` and `b` that is closest to `v`. -/
def limit (a b v : ℝ) : ℝ := max (min a b) (min (max a b) v)

/-- No limiter. -/
def unlimited (_ _ v : ℝ) : ℝ := v

/-- Linear interpolation between `a` and `b`, at distance `d` from `a` in units of the spacing. -/
def linear (d a b : ℝ) : ℝ := a + d * (b - a)

/-- Weights in the horizontal. `dlon` and `clon` belong to one row each, because the longitudes of the points differ
from row to row. -/
structure HorizontalWeights where
  /-- `PDLAT`, distance from the second row in units of the spacing of the two inner rows. -/
  dlat : ℝ
  /-- `PDLO`. -/
  dlon : Fin 4 → ℝ
  /-- `PCLO`, used on the two inner rows. -/
  clon : Fin 4 → Fin 3 → ℝ
  /-- `PCLA`. -/
  clat : Fin 3 → ℝ

/-- Twelve points: row `j` from north to south, point `i` from west to east. `LAIDDI`, and the two inner levels of
`LAITRI`. -/
def horizontal (q : ℝ → ℝ → ℝ → ℝ) (w : HorizontalWeights) (f : Fin 4 → Fin 4 → ℝ) : ℝ :=
  let z₁ := q (f 1 1) (f 1 2) (weightedValue (w.clon 1) (f 1))
  let z₂ := q (f 2 1) (f 2 2) (weightedValue (w.clon 2) (f 2))
  q z₁ z₂ (weightedValue w.clat ![linear (w.dlon 0) (f 0 1) (f 0 2), z₁, z₂, linear (w.dlon 3) (f 3 1) (f 3 2)])

/-- The four inner points, linear. -/
def bilinear (w : HorizontalWeights) (f : Fin 4 → Fin 4 → ℝ) : ℝ :=
  linear w.dlat (linear (w.dlon 1) (f 1 1) (f 1 2)) (linear (w.dlon 2) (f 2 1) (f 2 2))

/-- `LAITRI`, with the level as the first index. `KQM = 0` has no limiter, `KQM = 1` only `qh` and `KQM = 2` both. -/
def full (qh qv : ℝ → ℝ → ℝ → ℝ) (w : HorizontalWeights) (v : Fin 3 → ℝ) (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  let z₁ := horizontal qh w (f 1)
  let z₂ := horizontal qh w (f 2)
  qv z₁ z₂ (weightedValue v ![bilinear w (f 0), z₁, z₂, bilinear w (f 3)])

/-- `LAITLI`. -/
def trilinear (w : HorizontalWeights) (dver : ℝ) (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  linear dver (bilinear w (f 1)) (bilinear w (f 2))

/-- The smallest value at the eight inner points, `LAMINMAXINT`. -/
def innerMin (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 × Fin 2 =>
    f p.1.succ.castSucc p.2.1.succ.castSucc p.2.2.succ.castSucc

/-- The largest value at the eight inner points, `LAMINMAXINT`. -/
def innerMax (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 × Fin 2 =>
    f p.1.succ.castSucc p.2.1.succ.castSucc p.2.2.succ.castSucc

/-- The limiter of `LAITRIQM3D` with `KQM = 2`. There `v` is `full unlimited unlimited w v' f`. -/
def limitInner (f : Fin 4 → Fin 4 → Fin 4 → ℝ) (v : ℝ) : ℝ := max (innerMin f) (min (innerMax f) v)

/-! ### No new extremes -/

variable {lo hi : ℝ}

theorem limit_mem {a b : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (v : ℝ) : limit a b v ∈ Set.Icc lo hi :=
  ⟨le_max_of_le_left (le_min ha.1 hb.1),
    max_le ((min_le_left _ _).trans ha.2) ((min_le_left _ _).trans (max_le ha.2 hb.2))⟩

/-- A value within the range is not changed. -/
theorem limit_eq_self {a b v : ℝ} (hv : v ∈ Set.uIcc a b) : limit a b v = v := by
  rw [limit, min_eq_right hv.2, max_eq_right hv.1]

/-- **The limited 12-point interpolation makes no new extremes.** -/
theorem horizontal_limit_mem (w : HorizontalWeights) {f : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)), f j i ∈ Set.Icc lo hi) :
    horizontal limit w f ∈ Set.Icc lo hi :=
  limit_mem (limit_mem (hf 1 (by simp) 1 (by simp)) (hf 1 (by simp) 2 (by simp)) _)
    (limit_mem (hf 2 (by simp) 1 (by simp)) (hf 2 (by simp) 2 (by simp)) _) _

/-- **The limited 32-point interpolation makes no new extremes.** -/
theorem full_limit_mem (w : HorizontalWeights) (v : Fin 3 → ℝ) {f : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc lo hi) : full limit limit w v f ∈ Set.Icc lo hi :=
  limit_mem (horizontal_limit_mem w (hf 1 (by simp))) (horizontal_limit_mem w (hf 2 (by simp))) _

theorem innerMin_le_innerMax (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : innerMin f ≤ innerMax f :=
  (Finset.inf'_le _ (Finset.mem_univ 0)).trans (Finset.le_sup' (fun p : Fin 2 × Fin 2 × Fin 2 =>
    f p.1.succ.castSucc p.2.1.succ.castSucc p.2.2.succ.castSucc) (Finset.mem_univ 0))

/-- **The three-dimensional limiter makes no new extremes.** -/
theorem limitInner_mem (f : Fin 4 → Fin 4 → Fin 4 → ℝ) (v : ℝ) : limitInner f v ∈ Set.Icc (innerMin f) (innerMax f) :=
  ⟨le_max_left _ _, max_le (innerMin_le_innerMax f) (min_le_left _ _)⟩

theorem linear_mem {d a b : ℝ} (hd : d ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) :
    linear d a b ∈ Set.Icc lo hi := by
  have h1 := mul_nonneg hd.1 (sub_nonneg.2 hb.1)
  have h2 := mul_nonneg (sub_nonneg.2 hd.2) (sub_nonneg.2 ha.1)
  have h3 := mul_nonneg hd.1 (sub_nonneg.2 hb.2)
  have h4 := mul_nonneg (sub_nonneg.2 hd.2) (sub_nonneg.2 ha.2)
  constructor <;> rw [linear] <;> linarith

/-- **Linear interpolation makes no new extremes.** -/
theorem trilinear_mem {w : HorizontalWeights} {dver : ℝ} (hv : dver ∈ Set.Icc 0 1) (hlat : w.dlat ∈ Set.Icc 0 1)
    (h1 : w.dlon 1 ∈ Set.Icc 0 1) (h2 : w.dlon 2 ∈ Set.Icc 0 1) {f : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf : ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ j ∈ ({1, 2} : Set (Fin 4)), ∀ i ∈ ({1, 2} : Set (Fin 4)),
      f k j i ∈ Set.Icc lo hi) : trilinear w dver f ∈ Set.Icc lo hi := by
  have h (k : Fin 4) (hk : k ∈ ({1, 2} : Set (Fin 4))) : bilinear w (f k) ∈ Set.Icc lo hi :=
    linear_mem hlat (linear_mem h1 (hf k hk 1 (by simp) 1 (by simp)) (hf k hk 1 (by simp) 2 (by simp)))
      (linear_mem h2 (hf k hk 2 (by simp) 1 (by simp)) (hf k hk 2 (by simp) 2 (by simp)))
  exact linear_mem hv (h 1 (by simp)) (h 2 (by simp))

/-! ### Polynomials of low degree -/

/-- The weights that `LASCAW` computes for a point at latitude `θ` and longitude `l`. Row `j` is at latitude `lat j`,
and its points are at the longitudes `west j + (i - 1) * step j`. -/
noncomputable def pointWeights (lat west step : Fin 4 → ℝ) (θ l : ℝ) : HorizontalWeights where
  dlat := (θ - lat 1) / (lat 2 - lat 1)
  dlon j := (l - west j) / step j
  clon j := cubicWeight (fun i => ((i : ℕ) - 1 : ℝ)) ((l - west j) / step j)
  clat := cubicWeight lat θ

variable {lat west step : Fin 4 → ℝ} {θ l : ℝ}

private theorem row_cubic {s : ℝ} (hs : s ≠ 0) (a b west l : ℝ) :
    weightedValue (cubicWeight (fun i => ((i : ℕ) - 1 : ℝ)) ((l - west) / s))
      (fun i => a + b * (west + ((i : ℕ) - 1) * s)) = a + b * l := by
  have hx : Function.Injective fun i : Fin 4 => ((i : ℕ) - 1 : ℝ) := fun i j h => by
    simpa [Fin.val_inj] using h
  have h := weightedValue_cubicWeight_eval hx ((l - west) / s) (p := C (a + b * west) + C (b * s) * X)
    (by compute_degree!)
  simp only [eval_add, eval_mul, eval_C, eval_X] at h
  rw [show a + b * l = a + b * west + b * s * ((l - west) / s) by field_simp; ring, ← h]
  congr 1
  funext i
  ring

private theorem row_linear {s : ℝ} (hs : s ≠ 0) (a b west l : ℝ) :
    linear ((l - west) / s) (a + b * (west + (((1 : Fin 4) : ℕ) - 1) * s))
      (a + b * (west + (((2 : Fin 4) : ℕ) - 1) * s)) = a + b * l := by
  simp only [linear, Fin.coe_ofNat_eq_mod]
  norm_num
  field_simp
  ring

/-- **The 12-point interpolation reproduces** fields that are linear in longitude, with coefficients that are cubic in
latitude. -/
theorem horizontal_eval (hlat : Function.Injective lat) (hs : ∀ j, step j ≠ 0) {p r : ℝ[X]} (hp : p.natDegree ≤ 3)
    (hr : r.natDegree ≤ 3) : horizontal unlimited (pointWeights lat west step θ l)
      (fun j i => p.eval (lat j) + r.eval (lat j) * (west j + ((i : ℕ) - 1) * step j)) = p.eval θ + r.eval θ * l := by
  have h := weightedValue_cubicWeight_eval hlat θ (p := p + r * C l)
    ((natDegree_add_le _ _).trans (max_le hp ((natDegree_mul_C_le _ _).trans hr)))
  simp only [eval_add, eval_mul, eval_C] at h
  rw [← h, horizontal]
  simp only [unlimited, pointWeights, row_cubic (hs _), row_linear (hs _)]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **The 32-point interpolation reproduces** fields that are linear in longitude and in latitude, with coefficients
that are cubic in the vertical coordinate. -/
theorem full_eval {lev : Fin 4 → ℝ} (hlev : Function.Injective lev) (hlat : Function.Injective lat)
    (hs : ∀ j, step j ≠ 0) (η : ℝ) {p r s : ℝ[X]} (hp : p.natDegree ≤ 3) (hr : r.natDegree ≤ 3)
    (hq : s.natDegree ≤ 3) :
    full unlimited unlimited (pointWeights lat west step θ l) (cubicWeight lev η)
      (fun k j i => p.eval (lev k) + s.eval (lev k) * lat j + r.eval (lev k) * (west j + ((i : ℕ) - 1) * step j))
      = p.eval η + s.eval η * θ + r.eval η * l := by
  have h := weightedValue_cubicWeight_eval hlev η (p := p + s * C θ + r * C l)
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hp ((natDegree_mul_C_le _ _).trans hq)))
      ((natDegree_mul_C_le _ _).trans hr)))
  simp only [eval_add, eval_mul, eval_C] at h
  have inner (a b c : ℝ) : horizontal unlimited (pointWeights lat west step θ l)
      (fun j i => a + b * lat j + c * (west j + ((i : ℕ) - 1) * step j)) = a + b * θ + c * l := by
    have := horizontal_eval (west := west) (θ := θ) (l := l) hlat hs (p := C a + C b * X) (r := C c)
      (by compute_degree!) (by compute_degree!)
    simpa only [eval_add, eval_mul, eval_C, eval_X] using this
  have outer (a b c : ℝ) : bilinear (pointWeights lat west step θ l)
      (fun j i => a + b * lat j + c * (west j + ((i : ℕ) - 1) * step j)) = a + b * θ + c * l := by
    have h12 : lat 2 - lat 1 ≠ 0 := sub_ne_zero.2 (hlat.ne (by decide))
    simp only [bilinear, pointWeights, row_linear (hs _)]
    simp only [linear]
    field_simp
    ring
  rw [← h, full]
  simp only [unlimited, inner, outer]
  congr 1
  funext k
  fin_cases k <;> rfl

end Bjerknes.Advection

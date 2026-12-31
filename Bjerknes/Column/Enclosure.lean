module

public import Bjerknes.Column.Defs
public import Bjerknes.Numeric.Bounds

/-!
# Executable bounds for the discrete column

`Input` is a column with rational data. `Input.enclosures` computes rational bounds for every
quantity in `Column/Defs.lean`, and `Input.enclosures_spec` proves that the real-valued
definitions lie within them. The comparison with Fortran measures distances from these bounds.
-/

@[expose] public section

namespace Bjerknes.Column

open Finset Numeric

/-- A column with rational data. Names follow `Column/Defs.lean`. -/
structure Input where
  n : ℕ
  toppres : ℚ
  alphaTop : ℚ
  R : ℚ
  phis : ℚ
  ps : ℚ
  A : ℕ → ℚ
  B : ℕ → ℚ
  T : ℕ → ℚ

namespace Input

variable (x : Input)

/-- Half-level pressure, exactly. -/
def p (k : ℕ) : ℚ := x.A k + x.B k * x.ps

/-- What the bounds need: a positive `toppres`, pressure increasing downwards, and, if the top
layer is special, pressure of at least `toppres` below it. -/
structure Valid : Prop where
  toppres_pos : 0 < x.toppres
  increasing : ∀ i < x.n, x.p i < x.p (i + 1)
  below_top : x.p 0 ≤ x.toppres → x.toppres ≤ x.p 1

instance : Decidable x.Valid :=
  decidable_of_iff (0 < x.toppres ∧ (∀ i < x.n, x.p i < x.p (i + 1)) ∧
      (x.p 0 ≤ x.toppres → x.toppres ≤ x.p 1))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The pressure ratio whose logarithm is `delta`. -/
def ratio (i : ℕ) : ℚ :=
  if i = 0 ∧ x.p 0 ≤ x.toppres then x.p 1 / x.toppres else x.p (i + 1) / x.p i

/-- Bounds for `alpha`, from bounds for `delta`. -/
def alphaBounds (δ : ℕ → Bounds) (i : ℕ) : Bounds :=
  if i = 0 ∧ x.p 0 ≤ x.toppres then .exact x.alphaTop
  else (Bounds.exact 1).add ((δ i).scale (-(x.p i / (x.p (i + 1) - x.p i))))

/-- Bounds for `rtgr`, from bounds for `delta`. -/
def rtgrBounds (δ : ℕ → Bounds) (i : ℕ) : Bounds :=
  let Δp := x.p (i + 1) - x.p i
  let ΔB := x.B (i + 1) - x.B i
  if i = 0 ∧ x.p 0 ≤ x.toppres then .exact (ΔB / Δp)
  else (Bounds.exact (ΔB / Δp)).add
    ((δ i).scale ((x.A (i + 1) * x.B i - x.A i * x.B (i + 1)) / Δp / Δp))

/-- Bounds for half-level geopotential, from bounds for `delta`. -/
def halfBounds (δ : ℕ → Bounds) (k : ℕ) : Bounds :=
  (Bounds.exact x.phis).add (.sum (Ico k x.n) fun j => (δ j).scale (x.R * x.T j))

/-- Bounds for layer geopotential, from bounds for `delta` and half-level geopotential. -/
def layerBounds (δ φ : ℕ → Bounds) (i : ℕ) : Bounds :=
  (φ (i + 1)).add ((x.alphaBounds δ i).scale (x.R * x.T i))

/-- Bounds for the quantities that are not rational. -/
structure Enclosures where
  delta : ℕ → Bounds
  alpha : ℕ → Bounds
  rtgr : ℕ → Bounds
  half : ℕ → Bounds
  layer : ℕ → Bounds

/-- All bounds of a column. The logarithms and the half-level values are computed once. -/
def enclosures (prec terms : ℕ) : Enclosures :=
  let δ₀ := fun i => Bounds.log prec terms (x.ratio i)
  let δt := table x.n δ₀
  let δ := lookup δt δ₀
  let φt := table (x.n + 1) (x.halfBounds δ)
  let φ := lookup φt (x.halfBounds δ)
  ⟨δ, x.alphaBounds δ, x.rtgrBounds δ, φ, x.layerBounds δ φ⟩

section Spec

variable {x}

/-- Half-level pressure as a real number. -/
noncomputable abbrev pReal (x : Input) : ℕ → ℝ :=
  halfPressure (fun k => x.A k) (fun k => x.B k) x.ps

theorem pReal_eq (k : ℕ) : x.pReal k = x.p k := by
  simp [pReal, halfPressure, p]

theorem special_iff (i : ℕ) :
    IsSpecialTop x.toppres x.pReal i ↔ i = 0 ∧ x.p 0 ≤ x.toppres := by
  rw [IsSpecialTop, pReal_eq, Rat.cast_le]

theorem Valid.one_le_ratio (h : x.Valid) {i : ℕ} (hi : i < x.n) : 1 ≤ x.ratio i := by
  unfold ratio
  split_ifs with hs
  · exact (one_le_div h.toppres_pos).2 (h.below_top hs.2)
  · have hpos : 0 < x.p i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h.toppres_pos.trans (not_le.1 fun hle => hs ⟨rfl, hle⟩)
      · have hmono : ∀ k, 1 ≤ k → k ≤ i → x.p 1 ≤ x.p k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact fun _ => le_rfl
          | succ k _ ih => exact fun hki => (ih (by omega)).trans (h.increasing k (by omega)).le
        have h1 : 0 < x.p 1 := by
          rcases le_total (x.p 0) x.toppres with ht | ht
          · exact h.toppres_pos.trans_le (h.below_top ht)
          · exact (h.toppres_pos.trans_le ht).trans (h.increasing 0 (by omega))
        exact h1.trans_le (hmono i hi0 le_rfl)
    exact (one_le_div hpos).2 (h.increasing i hi).le

theorem delta_eq (i : ℕ) : delta x.toppres x.pReal i = Real.log (x.ratio i) := by
  unfold delta ratio
  simp only [special_iff, pReal_eq]
  split_ifs <;> push_cast <;> rfl

/-- **The bounds are correct.** For valid data, every real-valued quantity of the column lies
within the computed bounds. -/
theorem enclosures_spec (h : x.Valid) (prec terms : ℕ) :
    let e := x.enclosures prec terms
    let T : ℕ → ℝ := fun i => x.T i
    let δ := Column.delta x.toppres x.pReal
    let α := Column.alpha x.toppres x.alphaTop x.pReal
    (∀ i < x.n, (e.delta i).Encloses (δ i) ∧ (e.alpha i).Encloses (α i) ∧
        (e.rtgr i).Encloses
          (Column.rtgr x.toppres (fun k => x.A k) (fun k => x.B k) x.ps i) ∧
        (e.layer i).Encloses (layerGeopotential x.n x.R x.phis T δ α i)) ∧
      ∀ k ≤ x.n, (e.half k).Encloses (halfGeopotential x.n x.R x.phis T δ k) := by
  intro e T δ α
  simp only [e, enclosures, lookup_table]
  set δb : ℕ → Bounds := fun i => Bounds.log prec terms (x.ratio i)
  have hδ : ∀ i < x.n, (δb i).Encloses (δ i) := fun i hi => by
    have := Bounds.encloses_log prec terms (h.one_le_ratio hi)
    rwa [← delta_eq] at this
  have hα : ∀ i < x.n, (x.alphaBounds δb i).Encloses (α i) := fun i hi => by
    simp only [α, alpha, alphaBounds, special_iff]
    split_ifs with hs
    · exact Bounds.encloses_exact _
    · convert (Bounds.encloses_exact 1).add ((hδ i hi).scale (-(x.p i / (x.p (i + 1) - x.p i))))
        using 1
      simp only [diff, pReal_eq, δ]
      push_cast
      ring
  have hhalf : ∀ k ≤ x.n, (x.halfBounds δb k).Encloses
      (halfGeopotential x.n x.R x.phis T δ k) := fun k _ => by
    refine (Bounds.encloses_exact _).add (Bounds.encloses_sum fun j hj => ?_)
    convert (hδ j (mem_Ico.1 hj).2).scale (x.R * x.T j) using 1
    push_cast
    rfl
  refine ⟨fun i hi => ⟨hδ i hi, hα i hi, ?_, ?_⟩, hhalf⟩
  · simp only [rtgr, rtgrBounds, special_iff]
    split_ifs with hs
    · convert Bounds.encloses_exact _ using 1
      simp only [diff, pReal_eq]
      push_cast
      rfl
    · convert (Bounds.encloses_exact ((x.B (i + 1) - x.B i) / (x.p (i + 1) - x.p i))).add
        ((hδ i hi).scale ((x.A (i + 1) * x.B i - x.A i * x.B (i + 1)) / (x.p (i + 1) - x.p i)
          / (x.p (i + 1) - x.p i))) using 1
      simp only [diff, pReal_eq, δ]
      push_cast
      ring
  · have hL : layerGeopotential x.n x.R x.phis T δ α i
        = halfGeopotential x.n x.R x.phis T δ (i + 1) + ((x.R * x.T i : ℚ) : ℝ) * α i := by
      simp only [layerGeopotential, T]
      push_cast
      ring
    rw [hL]
    exact (hhalf (i + 1) hi).add ((hα i hi).scale (x.R * x.T i))

end Spec

end Input

end Bjerknes.Column

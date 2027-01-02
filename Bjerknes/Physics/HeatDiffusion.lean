module

public import Bjerknes.Dynamics.Pentadiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Turbulent diffusion of heat and water

`VDFDIFH` (`arpifs/phys_ec/vdfdifh.F90`, CY48R1.1) mixes static energy and water vertically, both in the same way, so
here is one of them. How strong the mixing is, how much air updraughts carry and what the surface scheme does are
given.

The program takes the values in the fluxes from after the step (`rate`), which gives a tridiagonal system. An
updraught carries air up with the value that it has at each height (`air`), and around it the air sinks. The program
solves the system by elimination (`new`).
* `one_le_pivot`, `new_eq`, `new_unique`: **the elimination never divides by a number below 1, and finds the only
  solution.**
* `new_last`, `slope_mem`: **the value of the lowest layer depends linearly on the flux into the ground.** The program
  finds this relation before the flux is known and gives it to the surface scheme, which then finds both together.
* `sum_rate`, `sum_tendency`: **mixing and updraughts only move heat and water.** The column loses exactly what the
  ground takes.
* `le_new`: values that would have to grow are too small. So `le_new_of_lift_eq_zero` and `le_last_of_lift_eq_zero`:
  **mixing alone takes no value below a bound** that all layers meet before the step, and also with the other rates of
  change over the longer step and the flux into the ground. For water the bound is 0. In the longer step the other
  processes can use up the water of a layer that has some left after the step itself. Then mixing can make water
  negative; an example is in the tests. **With updraughts this can happen without other processes**, because the water
  that they take from a layer does not depend on what is left there. An example is in the tests too. Whether either
  happens in the model is not known.
* `nonneg_new`: **the same with updraughts, if from no layer they take more than it has.** This is sufficient, not
  necessary: it leaves out what the sinking air and the mixing bring.

By default (`RVDIFTS = 1.5`, `LWDS = .FALSE.`) the program solves for a step that is 1.5 times as long, and takes the
mean rate of change over it (`tendency`). So the new value is a mean (`last_eq`).

The surface scheme (`SURFSEB`) is not part of this. The program calls it twice, the first time for the evaporation
that plants would have without stress. The evaporation of snow under trees is a known part of the flux into the
ground. Its vapour carries no heat, because by default the heat capacity does not depend on vapour (`RVTMP2 = 0`). The
program also adds it to the fluxes that it returns, and divides the change of the skin temperature by the longer step;
this is written only in `turbulence/Heat.lean`. Left out are given fluxes at the ground (`LDFLUX1D`, for a model of
one column), snow in several layers (`LESNML`, off by default) and a planet of another size (`RPLDARE`). The
arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset Bjerknes.Dynamics

variable {K : Type*} [Field K]

/-- What the mixing of static energy or of water needs. The layers are `0, …, L` from the top of the model down. -/
structure HeatDiffusion (K : Type*) where
  /-- Mass of a layer per area, `(PAPHM1(JK) - PAPHM1(JK-1)) / RG`. -/
  mass : ℕ → K
  /-- `PCFH`: density times diffusivity over distance, between layer `k` and the one below it. -/
  mix : ℕ → K
  /-- `PMFLX`: the mass that updraughts carry up from layer `k + 1` to layer `k`. -/
  lift : ℕ → K
  /-- `PSLUH` or `PQTUH`: the static energy or the water of the updraughts there. -/
  air : ℕ → K
  /-- `PSLGE` or `PQTE`: the rate of change from the processes before, including the dynamics. -/
  before : ℕ → K
  /-- The value before the step. -/
  old : ℕ → K

namespace HeatDiffusion

variable (d : HeatDiffusion K) (L : ℕ) (s J : K)

/-- `ZAA`, the matrix below the diagonal, for a step `s`. -/
def sub (k : ℕ) : K := if k = 0 then 0 else -(d.mix (k - 1) + d.lift (k - 1)) * (s / d.mass k)

/-- `ZCC`, the matrix above the diagonal. -/
def sup (k : ℕ) : K := if k < L then -d.mix k * (s / d.mass k) else 0

/-- `ZBB`, the diagonal. -/
def diag (k : ℕ) : K :=
  1 + ((if k = 0 then 0 else d.mix (k - 1)) + if k < L then d.mix k + d.lift k else 0) * (s / d.mass k)

/-- `ZTYY` or `ZQYY`, the right-hand side, if the ground takes the flux `J` from the lowest layer. -/
def rhs (k : ℕ) : K :=
  d.old k + s * d.before k + ((if k < L then d.lift k * d.air k else -J)
    - if k = 0 then 0 else d.lift (k - 1) * d.air (k - 1)) * (s / d.mass k)

/-- `PTDIF` or `PQDIF`: the solution by elimination. -/
def new (k : ℕ) : K := elimination (d.sub s) (d.diag L s) (d.sup L s) (d.rhs L s J) L k

/-- The downward flux at the upper boundary of layer `k`, for the values `x`. Around the updraughts the air sinks. -/
def flux (x : ℕ → K) : ℕ → K
  | 0 => 0
  | k + 1 => if k < L then d.mix k * (x k - x (k + 1)) + d.lift k * (x k - d.air k) else J

/-- The rate of change from mixing and updraughts, for the values `x`. -/
def rate (x : ℕ → K) (k : ℕ) : K := (d.flux L J x k - d.flux L J x (k + 1)) / d.mass k

/-- `ZASL`, and `ZAQL`: how much the new value of the lowest layer changes with the flux into the ground. -/
def slope : K := -(s / d.mass L) / pivot (d.sub s) (d.diag L s) (d.sup L s) L

variable {d L s J}

/-- The rows of the system say that the values change by the rate at their new value. -/
theorem isRow_iff_rate {x : ℕ → K} {k : ℕ} (hk : k ≤ L) :
    IsRow (d.sub s) (d.diag L s) (d.sup L s) (d.rhs L s J) L x k ↔
      x k = d.old k + s * d.before k + s * d.rate L J x k := by
  rw [IsRow, ← sub_eq_zero, ← sub_eq_zero (a := x k)]
  refine iff_of_eq (congrArg (· = 0) ?_)
  rcases k with - | k
  · by_cases h : 0 < L <;> simp [diag, sup, rhs, rate, flux, h] <;> ring
  · have h : k < L := hk
    by_cases h' : k + 1 < L <;> simp [sub, diag, sup, rhs, rate, flux, h, h'] <;> ring

/-- **The lowest layer and the flux into the ground have a linear relation**, which the program gives to the surface
scheme before the flux is known. `E` is a part of the flux that is known, the evaporation of snow under trees. -/
theorem new_last (E : K) : d.new L s (J + E) L = d.slope L s * J + d.new L s E L := by
  rw [new, new, elimination_last, elimination_last, slope]
  have h : ∀ k < L, forward (d.sub s) (d.diag L s) (d.sup L s) (d.rhs L s (J + E)) k =
      forward (d.sub s) (d.diag L s) (d.sup L s) (d.rhs L s E) k := by
    intro k
    induction k with
    | zero => intro hk; simp [forward, rhs, hk]
    | succ k ih => intro hk; rw [forward, forward, ih (by omega)]; simp [rhs, hk]
  rcases L with - | L
  · simp only [forward, rhs, lt_irrefl, ite_false]; ring
  · rw [forward, forward, h L (by omega)]
    simp only [rhs, lt_irrefl, ite_false]
    ring

section Order

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The conditions under which the theorems hold. -/
structure Regular (d : HeatDiffusion K) (L : ℕ) : Prop where
  mass : ∀ k ≤ L, 0 < d.mass k
  mix : ∀ k < L, 0 ≤ d.mix k
  lift : ∀ k < L, 0 ≤ d.lift k

/-- **The elimination never divides by a number below 1.** The sum of a row can be negative where the updraughts get
weaker downward. But what one layer loses the others get, so the columns are dominated by the diagonal once each row
is multiplied by the mass of its layer. -/
theorem one_le_pivot (h : d.Regular L) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ L) :
    1 ≤ pivot (d.sub s) (d.diag L s) (d.sup L s) k := by
  have key : ∀ k ≤ L, 1 + (if k < L then d.mix k + d.lift k else 0) * (s / d.mass k)
      ≤ pivot (d.sub s) (d.diag L s) (d.sup L s) k := by
    intro k
    induction k with
    | zero => intro _; simp [pivot, diag]
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      rw [ite_eq_left (show k < L by omega)] at hp
      have hm := h.mix k (by omega)
      have hl := h.lift k (by omega)
      have h₁ : 0 ≤ s / d.mass k := div_nonneg hs (h.mass k (by omega)).le
      have h₂ : 0 ≤ s / d.mass (k + 1) := div_nonneg hs (h.mass _ hk).le
      have h₃ := mul_nonneg (add_nonneg hm hl) h₁
      have hpos : 0 < pivot (d.sub s) (d.diag L s) (d.sup L s) k := by linarith
      have h₆ : d.sub s (k + 1) * d.sup L s k / pivot (d.sub s) (d.diag L s) (d.sup L s) k
          ≤ d.mix k * (s / d.mass (k + 1)) := by
        rw [div_le_iff₀ hpos]
        simp only [sub, sup, ite_eq_left (show k < L by omega), Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg hm h₂)
        nlinarith [mul_nonneg hm h₂]
      rw [pivot, diag]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      linarith
  have h₀ : 0 ≤ (if k < L then d.mix k + d.lift k else 0) * (s / d.mass k) := by
    refine mul_nonneg ?_ (div_nonneg hs (h.mass k hk).le)
    split_ifs with hl
    · exact add_nonneg (h.mix k hl) (h.lift k hl)
    · rfl
  linarith [key k hk]

theorem pivot_pos (h : d.Regular L) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ L) :
    0 < pivot (d.sub s) (d.diag L s) (d.sup L s) k := zero_lt_one.trans_le (one_le_pivot h hs hk)

/-- **The program finds the values that change by the rate at their new value**, with the flux `J` into the ground. -/
theorem new_eq (h : d.Regular L) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ L) :
    d.new L s J k = d.old k + s * d.before k + s * d.rate L J (d.new L s J) k :=
  (isRow_iff_rate hk).1 <| elimination_solves (fun _ hj => (pivot_pos h hs hj).ne') hk

/-- **There are no others.** -/
theorem new_unique (h : d.Regular L) (hs : 0 ≤ s) {x : ℕ → K}
    (hx : ∀ k ≤ L, x k = d.old k + s * d.before k + s * d.rate L J x k) {k : ℕ} (hk : k ≤ L) :
    x k = d.new L s J k :=
  elimination_unique (fun _ hj => (pivot_pos h hs hj).ne') (fun _ hj => (isRow_iff_rate hj).2 (hx _ hj)) hk

/-- A flux into the ground lowers the value of the lowest layer, and mixing makes this weaker. -/
theorem slope_mem (h : d.Regular L) (hs : 0 ≤ s) : -(s / d.mass L) ≤ d.slope L s ∧ d.slope L s ≤ 0 := by
  have h₀ : 0 ≤ s / d.mass L := div_nonneg hs (h.mass L le_rfl).le
  rw [slope, neg_div, neg_le_neg_iff, neg_nonpos]
  exact ⟨div_le_self h₀ (one_le_pivot h hs le_rfl), div_nonneg h₀ (pivot_pos h hs le_rfl).le⟩

/-- **Values that would have to grow are too small.** -/
theorem le_new (h : d.Regular L) (hs : 0 ≤ s) {x : ℕ → K}
    (hx : ∀ k ≤ L, x k ≤ d.old k + s * d.before k + s * d.rate L J x k) {k : ℕ} (hk : k ≤ L) : x k ≤ d.new L s J k := by
  -- The difference solves the system with what `x` lacks.
  let lack (k : ℕ) : K := d.old k + s * d.before k + s * d.rate L J x k - x k
  set e : HeatDiffusion K := { d with air := 0, before := 0, old := lack } with he
  have hr : ∀ j ≤ L, d.new L s J j - x j = e.new L s 0 j := fun j hj => by
    refine new_unique (d := e) (x := fun j => d.new L s J j - x j) ⟨h.mass, h.mix, h.lift⟩ hs (fun i hi => ?_) hj
    have := new_eq (J := J) h hs hi
    have hl : e.rate L 0 (fun j => d.new L s J j - x j) i = d.rate L J (d.new L s J) i - d.rate L J x i := by
      rcases i with - | i
      · by_cases h : 0 < L
        · simp [rate, flux, he, h]; ring
        · simp [rate, flux, h]
      · have h : i < L := hi
        by_cases h' : i + 1 < L <;> simp [rate, flux, he, h, h'] <;> ring
    rw [hl]
    simp only [he, lack, Pi.zero_apply]
    linear_combination this
  rw [← sub_nonneg, hr k hk]
  have hq {j : ℕ} (hj : j ≤ L) : 0 ≤ s / d.mass j := div_nonneg hs (h.mass j hj).le
  refine elimination_nonneg (fun j hj => pivot_pos (d := e) ⟨h.mass, h.mix, h.lift⟩ hs hj) (fun j hj => ?_)
    (fun j hj => ?_) (fun j hj => ?_) hk
  · simp only [sub]
    split_ifs with h₀
    · rfl
    · have := mul_nonneg (add_nonneg (h.mix (j - 1) (by omega)) (h.lift (j - 1) (by omega))) (hq hj)
      simp only [he]; linarith
  · simp only [sup]
    split_ifs with h₀
    · have := mul_nonneg (h.mix j h₀) (hq hj)
      simp only [he]; linarith
    · rfl
  · simpa [rhs, he, lack] using hx j hj

/-- **Updraughts make no value negative either, if from no layer they take more than it has.** What a layer has is its
value with the other rates of change over the longer step added, and what the updraughts bring from below. From the
lowest layer the ground takes its part too. -/
theorem nonneg_new (h : d.Regular L) (hs : 0 ≤ s)
    (ht : ∀ k ≤ L, (if k = 0 then 0 else d.lift (k - 1) * d.air (k - 1)) * (s / d.mass k) ≤
      d.old k + s * d.before k + (if k < L then d.lift k * d.air k else -J) * (s / d.mass k)) {k : ℕ} (hk : k ≤ L) :
    0 ≤ d.new L s J k := by
  refine le_new (x := fun _ => 0) h hs (fun j hj => ?_) hk
  have := ht j hj
  rcases j with - | j
  · by_cases h₁ : 0 < L <;> simp [rate, flux, h₁] at this ⊢ <;> linear_combination this
  · have h₀ : j < L := hj
    by_cases h₁ : j + 1 < L <;> simp [rate, flux, h₀, h₁] at this ⊢ <;> linear_combination this

/-- **Mixing alone takes no value below `c`**, if in every layer the old value is at least `c` with the other rates of
change over the longer step added and the flux into the ground taken from the lowest layer. With updraughts this can
fail. -/
theorem le_new_of_lift_eq_zero (h : d.Regular L) (hs : 0 ≤ s) (hl : ∀ k < L, d.lift k = 0) {c : K}
    (hc : ∀ k ≤ L, c ≤ d.old k + s * d.before k - if k < L then 0 else s / d.mass k * J) {k : ℕ} (hk : k ≤ L) :
    c ≤ d.new L s J k := by
  refine le_new (x := fun _ => c) h hs (fun j hj => (hc j hj).trans_eq ?_) hk
  have h₁ : d.flux L J (fun _ => c) j = 0 := by
    rcases j with - | j
    · rfl
    · simp [flux, hl j (by omega), show j < L by omega]
  rw [rate, h₁, show d.flux L J (fun _ => c) (j + 1) = if j < L then d.mix j * (c - c) + d.lift j * (c - d.air j) else J
    from rfl]
  by_cases h₂ : j < L
  · simp [h₂, hl j h₂]
  · simp only [h₂, ite_false]; ring

end Order

/-- **Mixing and updraughts only move heat and water**: the column loses what the ground takes. -/
theorem sum_rate (x : ℕ → K) (hm : ∀ k ≤ L, d.mass k ≠ 0) :
    ∑ k ∈ range (L + 1), d.mass k * d.rate L J x k = -J := by
  have e : ∀ k ∈ range (L + 1), d.mass k * d.rate L J x k = d.flux L J x k - d.flux L J x (k + 1) := fun k hk => by
    have := hm k (by simpa [Nat.lt_succ_iff] using hk)
    rw [rate]; field_simp
  rw [sum_congr rfl e, sum_range_sub']
  simp [flux]

/-! ### The step of the program -/

section Step

variable (d L J) (dt a : K)

/-- `PSLGEVDF` or `PQTEVDF`: the rate of change from mixing. The program solves for a step that is `a` times as long,
`RVDIFTS = 1.5`, and takes the mean rate over it. -/
def tendency (k : ℕ) : K := (d.new L (a * dt) J k - d.old k) / (a * dt) - d.before k

/-- The value after the step. -/
def last (k : ℕ) : K := d.old k + dt * (d.before k + d.tendency L J dt a k)

end Step

variable {dt a : K}

/-- **The value after the step is a mean** of the old one and of the solution for the longer step. -/
theorem last_eq (ht : dt ≠ 0) (ha : a ≠ 0) (k : ℕ) :
    d.last L J dt a k = (1 - 1 / a) * d.old k + 1 / a * d.new L (a * dt) J k := by
  rw [last, tendency]
  field_simp
  ring

/-- **The column loses exactly what the ground takes.** -/
theorem sum_tendency [LinearOrder K] [IsStrictOrderedRing K] (h : d.Regular L) (ht : 0 < dt) (ha : 0 < a) :
    ∑ k ∈ range (L + 1), d.mass k * d.tendency L J dt a k = -J := by
  rw [← sum_rate (d.new L (a * dt) J) fun k hk => (h.mass k hk).ne']
  refine sum_congr rfl fun k hk => ?_
  have h₀ := (mul_pos ha ht).ne'
  rw [tendency, sub_eq_iff_eq_add.2, mul_eq_mul_left_iff]
  · exact Or.inl rfl
  · rw [div_eq_iff h₀, sub_eq_iff_eq_add]
    linear_combination new_eq (J := J) h (mul_pos ha ht).le (by simpa [Nat.lt_succ_iff] using hk)

/-- The same for the value after the step, if also every old value is at least `c`. -/
theorem le_last_of_lift_eq_zero [LinearOrder K] [IsStrictOrderedRing K] (h : d.Regular L) (ht : 0 < dt) (ha : 1 ≤ a)
    (hl : ∀ k < L, d.lift k = 0) {c : K} (ho : ∀ k ≤ L, c ≤ d.old k)
    (hc : ∀ k ≤ L, c ≤ d.old k + a * dt * d.before k - if k < L then 0 else a * dt / d.mass k * J) {k : ℕ}
    (hk : k ≤ L) : c ≤ d.last L J dt a k := by
  have ha' : 0 < a := by linarith
  have h₁ := le_new_of_lift_eq_zero h (mul_pos ha' ht).le hl hc hk
  have h₂ : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ ha ha'.le)
  have h₃ : 0 ≤ 1 / a := by positivity
  rw [last_eq ht.ne' ha'.ne']
  nlinarith [mul_le_mul_of_nonneg_left (ho k hk) h₂, mul_le_mul_of_nonneg_left h₁ h₃]

end HeatDiffusion

end Bjerknes.Physics

module

public import Bjerknes.Dynamics.Pentadiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Turbulent diffusion of the wind

`VDFDIFM` (`arpifs/phys_ec/vdfdifm.F90`, CY48R1.1) mixes the wind vertically and slows it over hills and mountains,
and `VDFINCR` (`vdfincr.F90`) turns the kinetic energy that is lost into heat. Both treat the two components of the
wind in the same way, so here is one. How strong the mixing and the drag are is given.

The program takes the wind in the fluxes and in the drag from after the step (`rate`), which gives a tridiagonal
system. It solves it by elimination (`new`).
* `one_le_pivot`, `new_eq`, `new_unique`: **the elimination never divides by a number below 1, and finds the only
  solution.**
* `abs_new_le`: **the solution is nowhere stronger than the strongest wind at the start**, with the other rates of
  change added, or the current of the ocean.
* `sum_rate`, `sum_mixing`: **mixing only moves momentum.** The column loses what the ground and the hills take.

By default (`RVDIFTS = 1.5`, `LWDS = .FALSE.`) the program solves for a step that is 1.5 times as long, and takes the
mean rate of change over it (`tendency`).
* `last_eq`: so the new wind is a mean, one third of the old wind and two thirds of the solution.
* `heating_eq`: the heat is the kinetic energy that the layer loses, in two parts, for mixing with the small hills and
  for the mountains.
* `le_sum_heating`: **the heat in the column is at least** what mixing, drag and the ground take from the solution,
  less the work of the explicit part and less `dt / 16` times the sum of `mass * before ^ 2`. **So over ground at rest
  and without an explicit part the column can lose heat, but only if the processes before, including the dynamics,
  change the wind in the same step.** An example is in the tests: they take away most of the wind, the solution for
  the longer step has the opposite sign, and the friction with the ground makes the wind stronger.

The arithmetic is exact. The program can also move momentum with the mass flux of the updraught, but a constant in it
(`ZMF = 0`) turns this off. The scheme with two solutions (`LWDS`) is not treated.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset Bjerknes.Dynamics

variable {K : Type*} [Field K]

/-- What the diffusion of one component of the wind needs. The layers are `0, …, L` from the top of the model down. -/
structure WindDiffusion (K : Type*) where
  /-- Mass of a layer per area, `(PAPHM1(JK) - PAPHM1(JK-1)) / RG`. -/
  mass : ℕ → K
  /-- `PCFM`: density times diffusivity over distance, between layer `k` and the one below it, or the ground. -/
  mix : ℕ → K
  /-- `PTODC`: the rate at which small hills slow the wind of a layer. -/
  hills : ℕ → K
  /-- `PSOC`: the same for mountains, where they block the air. -/
  mountains : ℕ → K
  /-- `PVOM`: the rate of change from the processes before, including the dynamics. -/
  before : ℕ → K
  /-- `PSOTEU`: the explicit part of the drag of mountains. -/
  push : ℕ → K
  /-- The wind before the step. -/
  old : ℕ → K
  /-- `PUCURR`: the velocity of the ground, which is that of the ocean current. -/
  ground : K

namespace WindDiffusion

variable (d : WindDiffusion K) (L : ℕ) (s : K)

/-- The rate at which hills and mountains slow the wind together. -/
def drag (k : ℕ) : K := d.hills k + d.mountains k

/-- `ZAA`, the matrix below the diagonal, for a step `s`. -/
def sub (k : ℕ) : K := if k = 0 then 0 else -d.mix (k - 1) * (s / d.mass k)

/-- `ZCC`, the matrix above the diagonal. -/
def sup (k : ℕ) : K := if k < L then -d.mix k * (s / d.mass k) else 0

/-- `ZBB`, the diagonal. -/
def diag (k : ℕ) : K :=
  1 + ((if k = 0 then 0 else d.mix (k - 1)) + d.mix k) * (s / d.mass k) + d.drag k * s

/-- `ZUYY`, the right-hand side, with the term of the ground. -/
def rhs (k : ℕ) : K :=
  d.old k + s * (d.before k + d.push k) + if k < L then 0 else d.mix k * (s / d.mass k) * d.ground

/-- `PUDIF`: the solution by elimination. -/
def new (k : ℕ) : K := elimination (d.sub s) (d.diag s) (d.sup L s) (d.rhs L s) L k

/-- The wind below layer `k`. -/
def below (x : ℕ → K) (k : ℕ) : K := if k < L then x (k + 1) else d.ground

/-- The downward flux of momentum at the upper boundary of layer `k`, for the wind `x`. -/
def stress (x : ℕ → K) : ℕ → K
  | 0 => 0
  | k + 1 => d.mix k * (x k - d.below L x k)

/-- The rate of change from mixing and the implicit drag, for the wind `x`. -/
def rate (x : ℕ → K) (k : ℕ) : K := (d.stress L x k - d.stress L x (k + 1)) / d.mass k - d.drag k * x k

variable {d L s}

/-- The rows of the system say that the wind changes by the rate at its new value. -/
theorem isRow_iff_rate {x : ℕ → K} {k : ℕ} (hk : k ≤ L) :
    IsRow (d.sub s) (d.diag s) (d.sup L s) (d.rhs L s) L x k ↔
      x k = d.old k + s * (d.before k + d.push k) + s * d.rate L x k := by
  rw [IsRow, ← sub_eq_zero, ← sub_eq_zero (a := x k)]
  refine iff_of_eq (congrArg (· = 0) ?_)
  rcases k with - | k
  · by_cases h : 0 < L <;> simp [diag, sup, rhs, rate, stress, below, h] <;> ring
  · have h : k < L := hk
    by_cases h' : k + 1 < L <;> simp [sub, diag, sup, rhs, rate, stress, below, h, h'] <;> ring

section Order

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The conditions under which the theorems hold. -/
structure Regular (d : WindDiffusion K) (L : ℕ) : Prop where
  mass : ∀ k ≤ L, 0 < d.mass k
  mix : ∀ k ≤ L, 0 ≤ d.mix k
  hills : ∀ k ≤ L, 0 ≤ d.hills k
  mountains : ∀ k ≤ L, 0 ≤ d.mountains k

theorem Regular.drag (h : d.Regular L) (k : ℕ) (hk : k ≤ L) : 0 ≤ d.drag k :=
  add_nonneg (h.hills k hk) (h.mountains k hk)

/-- **The elimination never divides by a number below 1.** -/
theorem one_le_pivot (h : d.Regular L) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ L) :
    1 ≤ pivot (d.sub s) (d.diag s) (d.sup L s) k := by
  have key : ∀ k ≤ L, 1 + d.mix k * (s / d.mass k) ≤ pivot (d.sub s) (d.diag s) (d.sup L s) k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := mul_nonneg (h.drag 0 hk) hs
      simp only [pivot, diag, ite_true, zero_add]
      linarith
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hm := h.mix k (by omega)
      have h₁ : 0 ≤ s / d.mass k := div_nonneg hs (h.mass k (by omega)).le
      have h₂ : 0 ≤ s / d.mass (k + 1) := div_nonneg hs (h.mass _ hk).le
      have h₃ := mul_nonneg hm h₁
      have h₄ := mul_nonneg hm h₂
      have h₅ := mul_nonneg (h.drag _ hk) hs
      have hpos : 0 < pivot (d.sub s) (d.diag s) (d.sup L s) k := by linarith
      have h₆ : d.sub s (k + 1) * d.sup L s k / pivot (d.sub s) (d.diag s) (d.sup L s) k
          ≤ d.mix k * (s / d.mass (k + 1)) := by
        rw [div_le_iff₀ hpos]
        simp only [sub, sup, ite_eq_left (show k < L by omega), Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        nlinarith
      rw [pivot, diag]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      linarith
  have := mul_nonneg (h.mix k hk) (div_nonneg hs (h.mass k hk).le)
  linarith [key k hk]

/-- **The program finds the wind that changes by the rate at its new value.** -/
theorem new_eq (h : d.Regular L) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ L) :
    d.new L s k = d.old k + s * (d.before k + d.push k) + s * d.rate L (d.new L s) k :=
  (isRow_iff_rate hk).1 <| elimination_solves (fun _ hj => (zero_lt_one.trans_le (one_le_pivot h hs hj)).ne') hk

/-- **There is no other.** -/
theorem new_unique (h : d.Regular L) (hs : 0 ≤ s) {x : ℕ → K}
    (hx : ∀ k ≤ L, x k = d.old k + s * (d.before k + d.push k) + s * d.rate L x k) {k : ℕ} (hk : k ≤ L) :
    x k = d.new L s k :=
  elimination_unique (fun _ hj => (zero_lt_one.trans_le (one_le_pivot h hs hj)).ne')
    (fun _ hj => (isRow_iff_rate hj).2 (hx _ hj)) hk

/-- **The wind gets nowhere stronger than the strongest wind and the current at the start**, with the other rates of
change added. -/
theorem abs_new_le (h : d.Regular L) (hs : 0 ≤ s) {M : K} (hg : |d.ground| ≤ M)
    (hM : ∀ k ≤ L, |d.old k + s * (d.before k + d.push k)| ≤ M) {k : ℕ} (hk : k ≤ L) : |d.new L s k| ≤ M := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (L + 1)) (fun k => |d.new L s k|) ⟨0, by simp⟩
  have hjL : j ≤ L := by simpa [Nat.lt_succ_iff] using hj
  refine (hmax k (by simpa [Nat.lt_succ_iff] using hk)).trans ?_
  by_contra! hlt
  set x := d.new L s with hx
  have hx' {i : ℕ} (hi : i ≤ L) : |x i| ≤ |x j| := hmax i (by simpa [Nat.lt_succ_iff] using hi)
  have hr : 0 ≤ s / d.mass j := div_nonneg hs (h.mass j hjL).le
  have hb : |d.below L x j| ≤ |x j| := by
    rw [below]; split_ifs with hl
    · exact hx' hl
    · exact hg.trans hlt.le
  -- At the largest value neither mixing nor drag makes it larger.
  have hrate : x j * (s * d.rate L x j) ≤ 0 := by
    have e : x j * (s * d.rate L x j) = s / d.mass j * (x j * d.stress L x j - x j * d.stress L x (j + 1))
        - s * d.drag j * x j ^ 2 := by rw [rate]; ring
    have h₁ : x j * d.stress L x j ≤ 0 := by
      rcases j with - | i
      · simp [stress]
      · have hi := hx' (show i ≤ L by omega)
        have : x (i + 1) * x i ≤ x (i + 1) ^ 2 := by
          calc _ ≤ |x (i + 1) * x i| := le_abs_self _
            _ = |x (i + 1)| * |x i| := abs_mul _ _
            _ ≤ |x (i + 1)| * |x (i + 1)| := by gcongr
            _ = _ := by rw [abs_mul_abs_self, sq]
        simp only [stress, below, ite_eq_left (show i < L by omega)]
        nlinarith [h.mix i (by omega)]
    have h₂ : 0 ≤ x j * d.stress L x (j + 1) := by
      have : x j * d.below L x j ≤ x j ^ 2 := by
        calc _ ≤ |x j * d.below L x j| := le_abs_self _
          _ = |x j| * |d.below L x j| := abs_mul _ _
          _ ≤ |x j| * |x j| := by gcongr
          _ = _ := by rw [abs_mul_abs_self, sq]
      simp only [stress]
      nlinarith [h.mix j hjL]
    have h₃ := mul_nonneg (mul_nonneg hs (h.drag j hjL)) (sq_nonneg (x j))
    rw [e]
    nlinarith
  have hsq : x j ^ 2 ≤ x j * (d.old j + s * (d.before j + d.push j)) := by
    have := new_eq h hs hjL
    rw [← hx] at this
    calc x j ^ 2 = x j * x j := sq _
      _ = x j * (d.old j + s * (d.before j + d.push j)) + x j * (s * d.rate L x j) := by
        nth_rw 2 [this]; ring
      _ ≤ _ := by linarith
  have hpos : 0 < |x j| := (abs_nonneg _).trans_lt (hg.trans_lt hlt)
  have : |x j| * |x j| ≤ |x j| * M := by
    calc |x j| * |x j| = x j ^ 2 := by rw [abs_mul_abs_self, sq]
      _ ≤ _ := hsq
      _ ≤ |x j * (d.old j + s * (d.before j + d.push j))| := le_abs_self _
      _ = |x j| * |d.old j + s * (d.before j + d.push j)| := abs_mul _ _
      _ ≤ |x j| * M := by gcongr; exact hM j hjL
  exact absurd (le_of_mul_le_mul_left this hpos) hlt.not_ge

end Order

/-- **Mixing only moves momentum**: the column changes by the stress at the ground and the drag. -/
theorem sum_rate (x : ℕ → K) (hm : ∀ k ≤ L, d.mass k ≠ 0) :
    ∑ k ∈ range (L + 1), d.mass k * d.rate L x k =
      -(d.stress L x (L + 1) + ∑ k ∈ range (L + 1), d.mass k * (d.drag k * x k)) := by
  have e : ∀ k ∈ range (L + 1), d.mass k * d.rate L x k =
      d.stress L x k - d.stress L x (k + 1) - d.mass k * (d.drag k * x k) := fun k hk => by
    have := hm k (by simpa [Nat.lt_succ_iff] using hk)
    rw [rate]; field_simp
  rw [sum_congr rfl e, sum_sub_distrib, sum_range_sub', stress]
  ring

/-- The work of mixing and drag on the wind `x`. -/
theorem sum_rate_mul (x : ℕ → K) (hm : ∀ k ≤ L, d.mass k ≠ 0) :
    ∑ k ∈ range (L + 1), d.mass k * (d.rate L x k * x k) =
      -(∑ k ∈ range (L + 1), d.mix k * (x k - d.below L x k) ^ 2 + ∑ k ∈ range (L + 1), d.mass k * (d.drag k * x k ^ 2)
        + d.stress L x (L + 1) * d.ground) := by
  have e : ∀ k ∈ range (L + 1), d.mass k * (d.rate L x k * x k) =
      (d.stress L x k * x k - d.stress L x (k + 1) * d.below L x k)
        - d.mix k * (x k - d.below L x k) ^ 2 - d.mass k * (d.drag k * x k ^ 2) := fun k hk => by
    have := hm k (by simpa [Nat.lt_succ_iff] using hk)
    rw [rate]; field_simp; rw [stress]; ring
  have t : ∑ k ∈ range (L + 1), (d.stress L x k * x k - d.stress L x (k + 1) * d.below L x k) =
      -(d.stress L x (L + 1) * d.ground) := by
    have inner : ∑ k ∈ range L, d.stress L x (k + 1) * d.below L x k =
        ∑ k ∈ range L, d.stress L x (k + 1) * x (k + 1) :=
      sum_congr rfl fun k hk => by simp [below, mem_range.1 hk]
    have bottom : d.below L x L = d.ground := by simp [below]
    have top : d.stress L x 0 = 0 := rfl
    rw [sum_sub_distrib, sum_range_succ', sum_range_succ (fun k => d.stress L x (k + 1) * d.below L x k), inner, bottom,
      top]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, t]
  ring

/-! ### The step of the program -/

section Step

variable (d L) (dt a : K)

/-- The rate of change from mixing, drag and the explicit part, `PDTUVDF + PDTUSO`. The program solves for a step that
is `a` times as long, `RVDIFTS = 1.5`, and takes the mean rate over it. -/
def tendency (k : ℕ) : K := (d.new L (a * dt) k - d.old k) / (a * dt) - d.before k

/-- `PDTUSO`: the part of the mountains. -/
def wave (k : ℕ) : K := d.push k - d.mountains k * d.new L (a * dt) k

/-- `PDTUVDF`: the rest, mixing and small hills. -/
def mixing (k : ℕ) : K := d.tendency L dt a k - d.wave L dt a k

/-- The wind when mixing starts (`ZU1`). -/
def first (k : ℕ) : K := d.old k + dt * d.before k

/-- The wind after mixing (`ZU2`). -/
def middle (k : ℕ) : K := d.first dt k + dt * d.mixing L dt a k

/-- The wind after the step (`ZU3`). -/
def last (k : ℕ) : K := d.first dt k + dt * d.tendency L dt a k

/-- The kinetic energy that a layer loses per mass and time. `VDFINCR` turns it into heat. -/
def heating (k : ℕ) : K := (d.first dt k ^ 2 - d.last L dt a k ^ 2) / (2 * dt)

end Step

variable {dt a : K}

section Order

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem tendency_eq (h : d.Regular L) (ht : 0 < dt) (ha : 0 < a) {k : ℕ} (hk : k ≤ L) :
    d.tendency L dt a k = d.push k + d.rate L (d.new L (a * dt)) k := by
  have := new_eq h (mul_pos ha ht).le hk
  rw [tendency]
  have h₀ := (mul_pos ha ht).ne'
  rw [sub_eq_iff_eq_add, div_eq_iff h₀, sub_eq_iff_eq_add]
  linear_combination this

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The new wind is a mean** of the old one and of the solution for the longer step. -/
theorem last_eq (ht : dt ≠ 0) (ha : a ≠ 0) (k : ℕ) :
    d.last L dt a k = (1 - 1 / a) * d.old k + 1 / a * d.new L (a * dt) k := by
  rw [last, first, tendency]
  field_simp
  ring

/-- **Of the momentum that mixing and small hills take, the ground gets its stress and the hills the rest.** `VDFINCR`
adds this up to `PSTRTU` at the ground, positive downward. -/
theorem sum_mixing (h : d.Regular L) (ht : 0 < dt) (ha : 0 < a) :
    -∑ k ∈ range (L + 1), d.mass k * d.mixing L dt a k =
      d.stress L (d.new L (a * dt)) (L + 1) + ∑ k ∈ range (L + 1), d.mass k * (d.hills k * d.new L (a * dt) k) := by
  have e : ∀ k ∈ range (L + 1), d.mass k * d.mixing L dt a k = d.mass k * d.rate L (d.new L (a * dt)) k
      + d.mass k * (d.drag k * d.new L (a * dt) k) - d.mass k * (d.hills k * d.new L (a * dt) k) := fun k hk => by
    rw [mixing, tendency_eq h ht ha (by simpa [Nat.lt_succ_iff] using hk), wave, drag]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, sum_rate _ fun k hk => (h.mass k hk).ne']
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The two parts of the heat, `ZVDFDIS` and `ZSODIS` over the step, are the kinetic energy that the layer loses. -/
theorem heating_eq (k : ℕ) : ((d.first dt k ^ 2 - d.middle L dt a k ^ 2) / 2
    + (d.middle L dt a k ^ 2 - d.last L dt a k ^ 2) / 2) / dt = d.heating L dt a k := by
  rw [heating]
  ring

/-- **How much heat the column gets at least.** The first two sums are the energy that mixing and the drag take from the
solution for the longer step, the third is the work of the ground, the fourth that of the explicit part. The last is a
loss that only the rates of change from before can cause. -/
theorem le_sum_heating (h : d.Regular L) (ht : 0 < dt) (ha : 1 / 2 < a) :
    ∑ k ∈ range (L + 1), d.mix k * (d.new L (a * dt) k - d.below L (d.new L (a * dt)) k) ^ 2
      + ∑ k ∈ range (L + 1), d.mass k * (d.drag k * d.new L (a * dt) k ^ 2)
      + d.stress L (d.new L (a * dt)) (L + 1) * d.ground
      - ∑ k ∈ range (L + 1), d.mass k * (d.push k * d.new L (a * dt) k)
      - dt * (a - 1) ^ 2 / (4 * (a - 1 / 2)) * ∑ k ∈ range (L + 1), d.mass k * d.before k ^ 2
      ≤ ∑ k ∈ range (L + 1), d.mass k * d.heating L dt a k := by
  have hw := sum_rate_mul (d := d) (L := L) (d.new L (a * dt)) fun k hk => (h.mass k hk).ne'
  have ha' : 0 < a := by linarith
  have hb : 0 < a - 1 / 2 := by linarith
  have key : ∀ k ∈ range (L + 1), -(d.mass k * (d.rate L (d.new L (a * dt)) k * d.new L (a * dt) k))
      - d.mass k * (d.push k * d.new L (a * dt) k)
      - dt * (a - 1) ^ 2 / (4 * (a - 1 / 2)) * (d.mass k * d.before k ^ 2) ≤ d.mass k * d.heating L dt a k := by
    intro k hk
    have hk : k ≤ L := by simpa [Nat.lt_succ_iff] using hk
    have hm := h.mass k hk
    have e₁ := new_eq h (mul_pos ha' ht).le hk
    have e₂ := tendency_eq h ht ha' hk
    set x := d.new L (a * dt) k
    set r := d.rate L (d.new L (a * dt)) k
    have e₃ : d.heating L dt a k = -(r + d.push k) * x
        + dt * ((a - 1) * (r + d.push k) * d.before k + (a - 1 / 2) * (r + d.push k) ^ 2) := by
      rw [heating, last, first, e₂, e₁]
      field_simp
      ring
    have e₄ : (a - 1) * (r + d.push k) * d.before k + (a - 1 / 2) * (r + d.push k) ^ 2
        = (a - 1 / 2) * (r + d.push k + (a - 1) / (2 * (a - 1 / 2)) * d.before k) ^ 2
          - (a - 1) ^ 2 / (4 * (a - 1 / 2)) * d.before k ^ 2 := by
      have := hb.ne'
      generalize a - 1 / 2 = b at this ⊢
      field_simp
      ring
    have h₀ := mul_nonneg (mul_nonneg hm.le ht.le)
      (mul_nonneg hb.le (sq_nonneg (r + d.push k + (a - 1) / (2 * (a - 1 / 2)) * d.before k)))
    rw [e₃, e₄]
    linear_combination h₀
  have := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib, hw, ← mul_sum] at this
  linarith

end Order

end WindDiffusion

end Bjerknes.Physics

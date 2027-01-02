module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height of the boundary layer

`VDFDPBL` (`arpifs/phys_ec/vdfdpbl.F90`, CY48R1.1) looks for the height up to which the wind can keep the air mixed.
It compares each layer with the lowest one (`richardson`): how much lighter for its height the air is, against the
square of the wind. This is the bulk Richardson number, with no wind at the ground. The program goes up from the
ground to the first layer where the number is above 1/4, and interpolates between this layer and the one below
(`height`). `VDFMAIN` uses the height to look for fog and low cloud. Here layer `0` is the lowest one.
* `height_eq`: at this height the number, interpolated between the two layers, is exactly 1/4.
* `le_height`, `height_le`: **the height lies between the two layers.**
* `search_spec`: **in all layers below, the number is at most 1/4.**

If no layer is above 1/4, the program returns 1000 m. That turbulence stops at 1/4 is an assumption of the model.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K]

/-- `ZSV`: the static energy of a layer with the effect of vapour on the density, for the geopotential `φ`. -/
def moistStatic (cp r T q φ : K) : K := cp * T * (1 + r * q) + φ

/-- `ZRILEV`. `s` and `φ` are the static energy and the geopotential of a layer, `s₀` and `φ₀` those of the lowest one,
the first with `1e-10` added, and `w` is the square of the wind, or `REPDU2` if this is more. -/
def richardson (s₀ φ₀ s φ w : K) : K := (φ - φ₀) * ((s - s₀) / (s - φ)) / w

/-- `PDHPBL * RG`: between the geopotentials `φ` and `φ'` with the numbers `R` and `R'`, where the number is `c`. -/
def crossing (c R R' φ φ' : K) : K := ((R' - c) * φ + (c - R) * φ') / (R' - R)

theorem crossing_eq {c R R' φ φ' : K} (h : R' - R ≠ 0) (hφ : φ' - φ ≠ 0) :
    R + (crossing c R R' φ φ' - φ) / (φ' - φ) * (R' - R) = c := by
  rw [crossing]
  field_simp
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem le_crossing {c R R' φ φ' : K} (h : R ≤ c) (h' : c < R') (hφ : φ ≤ φ') : φ ≤ crossing c R R' φ φ' := by
  rw [crossing, le_div_iff₀ (by linarith)]
  nlinarith

theorem crossing_le {c R R' φ φ' : K} (h : R ≤ c) (h' : c < R') (hφ : φ ≤ φ') : crossing c R R' φ φ' ≤ φ' := by
  rw [crossing, div_le_iff₀ (by linarith)]
  nlinarith

/-- The first of the layers `k + 1, …, k + n` where the number `R` is above `c`. -/
def search (c : K) (R : ℕ → K) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, k => if c < R (k + 1) then some (k + 1) else search c R n (k + 1)

omit [Field K] [IsStrictOrderedRing K] in
/-- **The search stops at the first layer above `c`.** -/
theorem search_spec {c : K} {R : ℕ → K} {n k j : ℕ} (h : search c R n k = some j) :
    k < j ∧ j ≤ k + n ∧ c < R j ∧ ∀ i, k < i → i < j → R i ≤ c := by
  induction n generalizing k with
  | zero => simp [search] at h
  | succ n ih =>
    rw [search] at h
    split_ifs at h with hc
    · obtain rfl : k + 1 = j := by simpa using h
      exact ⟨by omega, by omega, hc, fun i h₁ h₂ => by omega⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih h
      refine ⟨by omega, by omega, h₃, fun i hi hj => ?_⟩
      rcases (show k + 1 ≤ i from hi).eq_or_lt with rfl | hi
      · exact not_lt.1 hc
      · exact h₄ i hi hj

omit [Field K] [IsStrictOrderedRing K] in
/-- If it finds none, no layer is above `c`. -/
theorem search_none {c : K} {R : ℕ → K} {n k : ℕ} (h : search c R n k = none) {i : ℕ} (hi : k < i) (hn : i ≤ k + n) :
    R i ≤ c := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [search] at h
    split_ifs at h with hc
    rcases (show k + 1 ≤ i from hi).eq_or_lt with rfl | hi
    · exact not_lt.1 hc
    · exact ih h hi (by omega)

/-- The number in layer `k` of a column with the temperatures `T`, the humidities `q`, the geopotentials `φ` and the
wind `u` and `v`. `ε` is the `1e-10` and `least` is `REPDU2`. -/
def bulkNumber (cp r ε least : K) (T q φ u v : ℕ → K) (k : ℕ) : K :=
  richardson (moistStatic cp r (T 0) (q 0) (φ 0) + ε) (φ 0) (moistStatic cp r (T k) (q k) (φ k)) (φ k)
    (max least (u k ^ 2 + v k ^ 2))

omit [IsStrictOrderedRing K] in
/-- In the lowest layer it is zero, the value with which the program starts. -/
theorem bulkNumber_zero (cp r ε least : K) (T q φ u v : ℕ → K) : bulkNumber cp r ε least T q φ u v 0 = 0 := by
  simp [bulkNumber, richardson]

/-- `PDHPBL` for `n + 1` layers with the geopotentials `φ`. `R` is `bulkNumber` in the program, zero in the lowest
layer, `unknown` is the height if the search finds nothing, and `c` is 1/4. -/
def height (g c unknown : K) (R φ : ℕ → K) (n : ℕ) : K :=
  match search c R n 0 with
  | some (k + 1) => crossing c (R k) (R (k + 1)) (φ k) (φ (k + 1)) / g
  | _ => unknown

variable {g c d : K} {R φ : ℕ → K} {n k : ℕ}

omit [IsStrictOrderedRing K] in
theorem height_of_search (h : search c R n 0 = some (k + 1)) :
    height g c d R φ n = crossing c (R k) (R (k + 1)) (φ k) (φ (k + 1)) / g := by
  rw [height, h]

omit [IsStrictOrderedRing K] in
theorem le_of_search (h₀ : R 0 = 0) (hc : 0 ≤ c) (h : search c R n 0 = some (k + 1)) : R k ≤ c ∧ c < R (k + 1) := by
  obtain ⟨-, -, h₁, h₂⟩ := search_spec h
  refine ⟨?_, h₁⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · rwa [h₀]
  · exact h₂ k hk (by omega)

/-- **At this height the interpolated number is `c`.** -/
theorem height_eq (hg : g ≠ 0) (h₀ : R 0 = 0) (hc : 0 ≤ c) (hφ : φ k < φ (k + 1)) (h : search c R n 0 = some (k + 1)) :
    R k + (g * height g c d R φ n - φ k) / (φ (k + 1) - φ k) * (R (k + 1) - R k) = c := by
  obtain ⟨h₁, h₂⟩ := le_of_search h₀ hc h
  rw [height_of_search h, mul_div_cancel₀ _ hg]
  exact crossing_eq (sub_pos.2 (h₁.trans_lt h₂)).ne' (sub_pos.2 hφ).ne'

/-- **It lies between the two layers.** -/
theorem le_height (hg : 0 < g) (h₀ : R 0 = 0) (hc : 0 ≤ c) (hφ : φ k ≤ φ (k + 1)) (h : search c R n 0 = some (k + 1)) :
    φ k / g ≤ height g c d R φ n := by
  obtain ⟨h₁, h₂⟩ := le_of_search h₀ hc h
  rw [height_of_search h]
  exact div_le_div_of_nonneg_right (le_crossing h₁ h₂ hφ) hg.le

theorem height_le (hg : 0 < g) (h₀ : R 0 = 0) (hc : 0 ≤ c) (hφ : φ k ≤ φ (k + 1)) (h : search c R n 0 = some (k + 1)) :
    height g c d R φ n ≤ φ (k + 1) / g := by
  obtain ⟨h₁, h₂⟩ := le_of_search h₀ hc h
  rw [height_of_search h]
  exact div_le_div_of_nonneg_right (crossing_le h₁ h₂ hφ) hg.le

end Bjerknes.Physics

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Updraughts of the mixed layer

Where the ground gives the air buoyancy, large eddies mix the lowest kilometre or two. `VDFHGHTN`
(`arpifs/phys_ec/vdfhghtn.F90`, CY48R1.1) finds how high this layer reaches, and how much mass the strongest updraughts
in it carry. This is `lift` in `HeatDiffusion.lean`. For the height it lets a parcel rise from the ground with `CUBASEN`
(`TestParcel.lean`), which also finds the cloud. The mass flux is an empirical formula, and only air without cloud has
one. Nothing here says that it is right.

What is proved:
* `highestLayer_le`, `highestLayer_spec`, `not_of_lt_highestLayer`: the top of the layer is the highest level that
  fulfils a condition, or the lowest level if there is none. In the program the condition is that the parcel rises and
  that the Richardson number is below 50. With stratocumulus the program takes the top of the cloud in its place.
* `baseFlux_eq_zero`: **without a flux of buoyancy from the ground there are no updraughts.**
* `liftAt_mem`: **the mass flux goes up only**, as `HeatDiffusion.lean` assumes, **and at most to the limit** that the
  program sets.
* `liftAt_le`: it is nowhere more than what the formula without the limit gives at a third of the height of the layer.
  The limit moves the highest value up in many columns.
* `abs_windAbove_sub_le`: **at each level the exchange with the air around never takes the wind in the updraughts
  further from the wind there.** By default the mixing of the wind does not use it (`ZMF` is zero in `VDFDIFM`).

The program finds four kinds of boundary layer: stable at the ground (0), without cloud (1), with a sheet of
stratocumulus (2) and with cumulus (3). The rules are written only in `turbulence/Updraught.lean`. The top is at most at
500 hPa. By default the strength of the inversion comes from the static energy (`LLEIS = .FALSE.`) and nothing is
perturbed at random (`LSPP`). These options are left out. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

/-! ### How high the mixed layer reaches -/

/-- `PKHVFL`: the flux of buoyancy from the ground, from the fluxes `wT` and `wq` of heat and water. Fluxes that go up
are negative. -/
def buoyancyFlux {K : Type*} [Field K] (R T wT wq : K) : K := wT + R * T * wq

/-- `PEIS`: how strong the inversion is, from the static energy `PSLGSM1` at about 700 hPa, at about 950 hPa and in the
lowest layer. It contains a part that grows with the water. -/
noncomputable def inversionStrength (cp s₇ s₉ s : ℝ) : ℝ := max (s₇ - s₉) (s₉ - s) * (1 / cp)

/-- `IINV`: the highest layer that satisfies `p`, without the first one. `L` is the lowest layer, and also the result if
there is none. The layers have the numbers of the program. -/
def highestLayer (p : ℕ → Bool) (L : ℕ) : ℕ := ((List.range' 2 (L - 1)).find? p).getD L

theorem highestLayer_le (p : ℕ → Bool) {L : ℕ} (hL : 2 ≤ L) : 2 ≤ highestLayer p L ∧ highestLayer p L ≤ L := by
  rw [highestLayer]
  cases h : (List.range' 2 (L - 1)).find? p with
  | none => exact ⟨hL, le_rfl⟩
  | some k =>
    have := List.mem_of_find?_eq_some h
    rw [List.mem_range'_1] at this
    simp only [Option.getD_some]; omega

/-- The highest layer satisfies `p`, if any does. -/
theorem highestLayer_spec (p : ℕ → Bool) (L : ℕ) : p (highestLayer p L) = true ∨ highestLayer p L = L := by
  rw [highestLayer]
  cases h : (List.range' 2 (L - 1)).find? p with
  | none => exact Or.inr rfl
  | some k => exact Or.inl (List.find?_some h)

/-- **Above the top no layer satisfies the condition.** -/
theorem not_of_lt_highestLayer {p : ℕ → Bool} {L k : ℕ} (hk : 2 ≤ k) (h : k < highestLayer p L) (hL : k ≤ L) :
    p k = false := by
  by_contra hp
  rw [Bool.not_eq_false] at hp
  rw [highestLayer] at h
  cases e : (List.range' 2 (L - 1)).find? p with
  | none =>
    exact absurd hp (by simpa using List.find?_eq_none.1 e k (List.mem_range'_1.2 (by omega)))
  | some j =>
    rw [e, Option.getD_some] at h
    rw [List.find?_range'_eq_some] at e
    have := e.2.2 k hk h
    simp [hp] at this

/-! ### The mass that the updraughts carry -/

/-- The mass flux at the upper boundary of the lowest layer, at the height `z`, without the limit. `zi` is the height of
the mixed layer, `J` the flux of buoyancy, `T` the temperature and `ρ` the density. -/
noncomputable def baseFlux (κ g z zi T J ρ : ℝ) : ℝ :=
  0.1 * 1.2 * (1.5 * κ * max 0 (-J) * g * z / T) ^ (0.33333 : ℝ) * (1 - z / zi) ^ (0.5 : ℝ) * ρ

/-- `ZMFMAX`, for the difference of pressure `dp` between the middle of the two layers and the step `dt`. -/
noncomputable def fluxLimit (g dt dp : ℝ) : ℝ := dp * (3 / (g * dt))

/-- `PMFLX`: the mass flux at the height `h` of a level above the one at `z`, which has the value `M`. -/
noncomputable def liftAt (M z zi limit h : ℝ) : ℝ := if h < zi then min (M * h / z * (1 - h / zi) ^ 2) limit else 0

theorem baseFlux_nonneg {κ g z zi T J ρ : ℝ} (hκ : 0 ≤ κ) (hg : 0 ≤ g) (hz : 0 ≤ z) (hi : z ≤ zi) (hT : 0 ≤ T)
    (hρ : 0 ≤ ρ) : 0 ≤ baseFlux κ g z zi T J ρ := by
  have h₁ : 0 ≤ 1 - z / zi := sub_nonneg.2 (div_le_one_of_le₀ hi (hz.trans hi))
  have h₂ : 0 ≤ max 0 (-J) := le_max_left _ _
  rw [baseFlux]; positivity

/-- **Without a flux of buoyancy from the ground there are no updraughts.** -/
theorem baseFlux_eq_zero {κ g z zi T J ρ : ℝ} (hJ : 0 ≤ J) : baseFlux κ g z zi T J ρ = 0 := by
  rw [baseFlux, max_eq_left (by linarith)]
  simp [Real.zero_rpow (show (0.33333 : ℝ) ≠ 0 by norm_num)]

/-- **Updraughts carry mass up only**, as the mixing of heat and water assumes, and at most the limit. -/
theorem liftAt_mem {M z zi limit h : ℝ} (hM : 0 ≤ M) (hz : 0 ≤ z) (hl : 0 ≤ limit) (hh : 0 ≤ h) :
    0 ≤ liftAt M z zi limit h ∧ liftAt M z zi limit h ≤ limit := by
  rw [liftAt]
  split_ifs
  · exact ⟨le_min (by positivity) hl, min_le_right _ _⟩
  · exact ⟨le_rfl, hl⟩

/-- **They are nowhere stronger than the formula without the limit at a third of the mixed layer.** -/
theorem liftAt_le {M z zi limit h : ℝ} (hM : 0 ≤ M) (hz : 0 < z) (hi : 0 < zi) :
    liftAt M z zi limit h ≤ 4 / 27 * (M * zi / z) := by
  rw [liftAt]
  split_ifs with h'
  · refine (min_le_left _ _).trans ?_
    have e : M * h / z * (1 - h / zi) ^ 2 = M * zi / z * (h / zi * (1 - h / zi) ^ 2) := by field_simp
    rw [e, mul_comm (4 / 27 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ : h / zi ≤ 1 := div_le_one_of_le₀ h'.le hi.le
    nlinarith [mul_nonneg (sq_nonneg (3 * (h / zi) - 1)) (by linarith : (0 : ℝ) ≤ 4 - 3 * (h / zi))]
  · positivity

/-! ### The wind in the updraughts -/

/-- `ZENTR`: how much air the updraughts exchange with the air around, for the mass flux `m'` at the level below and `m`
here. -/
noncomputable def windExchange (tiny m' m : ℝ) : ℝ := (if m' ≤ m then 0.9 else 0.1 * 0.5) * |(m - m') / (m + tiny)|

/-- `PUUH`: the wind in the updraughts, for the value `u'` at the level below and the wind `v` around. -/
def windAbove {K : Type*} [Field K] (e u' v : K) : K := (u' * (1 - e) + 2 * e * v) / (1 + e)

theorem windExchange_nonneg (tiny m' m : ℝ) : 0 ≤ windExchange tiny m' m := by
  rw [windExchange]; split_ifs <;> positivity

theorem windAbove_sub {K : Type*} [Field K] {e : K} (he : 1 + e ≠ 0) (u' v : K) :
    windAbove e u' v - v = (1 - e) / (1 + e) * (u' - v) := by
  rw [windAbove]; field_simp; ring

/-- **The exchange never takes the wind in the updraughts further from the wind around.** -/
theorem abs_windAbove_sub_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {e : K} (he : 0 ≤ e)
    (u' v : K) : |windAbove e u' v - v| ≤ |u' - v| := by
  have h : 0 < 1 + e := by linarith
  rw [windAbove_sub h.ne', abs_mul, abs_div, abs_of_pos h]
  refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one h).2 (abs_le.2 ⟨by linarith, by linarith⟩))

end Bjerknes.Physics

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Melting and freezing in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) limits how much ice and snow melts in a step (4.12), how much rain
freezes again after it has partly melted (4.13), and how much cloud liquid freezes below -38 °C (4.14). Melting takes
heat from the air and freezing gives heat to it. Does one of these processes, taken alone, carry the temperature past
the point where it should stop?

* `share_add`, `share_mem`: ice and snow melt in proportion to their amounts. Together they melt the smaller of the
  limit and what there is, and neither loses more than there is of it.
* `stops_at_zero`: melting alone does not cool the air below 0 °C if `h * (1 + x / 2) ≤ 1`. Here `h` is the time step
  divided by 7200 s, and `x` is the wet-bulb temperature in °C, as the program approximates it. The same holds for
  partly melted rain that freezes and warms the air towards 0 °C; there `x` is the temperature below 0 °C.
* `stops_at_zero_iff`: the exact condition, for air at `y` °C. `stops_at_zero_iff_of_eq`: where `x = y`, that is for
  melting in saturated air and always for freezing, it is the condition above, so **that one is needed**.
* `homogeneous_le`: freezing of cloud liquid alone never warms the air above -38 °C.

With a time step of 900 s the condition holds up to 14 °C, with 1800 s up to 6 °C, and with 3600 s up to 2 °C only. To
pass 0 °C from `y` degrees also takes more than about `3 y` g of ice and snow per kg of air. For melting this includes
what falls into the layer during the step: in a layer of 10 hPa and a step of 3600 s, snowfall of 1 mm per hour brings
about 10 g per kg. For freezing it is the rain in the layer at the start of the step only.

**This is not the temperature at the end of the step.** Saturated air that melting has cooled is supersaturated, and the
check at the end of the scheme (`SupersaturationCheck`) condenses vapour, which warms it again. For the example in
`BjerknesTest`, saturated air at 3 °C that melting alone cools to -0.75 °C, we estimate about 1 °C after the check.
Whether a step of the whole scheme ends below 0 °C because of this was not examined.

Latent heats and heat capacity are constant and the arithmetic is exact. The program leaves out amounts below 1e-14, and
the limiter that follows can only reduce the amounts. The program counts rain as partly melted if it was at most 80 % of
rain and snow where freezing began. Other rain freezes at an empirical rate, which is not treated here.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h γ x y q r Q M d : K}

/-- `ZMELTMAX` in 4.12, and `ZFRZMAX` in 4.13 for partly melted rain: the most that melts or freezes in a step. `h` is
`PTSPHY / RTAUMEL`, and `γ` is `ZRLDCP`, the amount whose melting cools the air by 1 K. -/
def phaseLimit (h γ x : K) : K := max (x * |h * (1 + x / 2)| * γ) 0

/-- `ZMELT`: what melts of the amount `q`, when there is `Q` of ice and snow together and the limit is `M`. -/
def share (q Q M : K) : K := min q (q / Q * M)

/-- `ZFRZMAX` in 4.14: the temperature is `d` below the threshold `RTHOMO`. -/
def homogeneousLimit (γ d : K) : K := max (d * γ) 0

private theorem share_eq (hq : 0 ≤ q) (hQ : 0 < Q) : share q Q M = q / Q * min Q M := by
  rw [mul_min_of_nonneg _ _ (by positivity), div_mul_cancel₀ _ hQ.ne', share]

/-- Ice and snow together melt the smaller of the limit and what there is. -/
theorem share_add (hq : 0 ≤ q) (hr : 0 ≤ r) (hQ : 0 < q + r) :
    share q (q + r) M + share r (q + r) M = min (q + r) M := by
  rw [share_eq hq hQ, share_eq hr hQ, ← add_mul, ← add_div, div_self hQ.ne', one_mul]

/-- What melts is not negative and not more than there is. -/
theorem share_mem (hq : 0 ≤ q) (hQ : 0 < Q) (hM : 0 ≤ M) : 0 ≤ share q Q M ∧ share q Q M ≤ q :=
  ⟨le_min hq (by positivity), min_le_left _ _⟩

/-- **When melting stops at 0 °C**, whatever the amount of ice and snow: `y` is the temperature in °C and `x` that of
the wet bulb. For freezing rain, both are the temperature below 0 °C. -/
theorem stops_at_zero_iff (hγ : 0 < γ) (hy : 0 ≤ y) :
    (∀ Q, 0 ≤ Q → 0 ≤ y - min Q (phaseLimit h γ x) / γ) ↔ x * |h * (1 + x / 2)| ≤ y := by
  have key : x * |h * (1 + x / 2)| ≤ y ↔ phaseLimit h γ x ≤ y * γ := by
    rw [phaseLimit, max_le_iff, mul_le_mul_iff_left₀ hγ]
    exact (and_iff_left (by positivity)).symm
  simp only [sub_nonneg, div_le_iff₀ hγ, key]
  exact ⟨fun H => (min_self (phaseLimit h γ x)).symm.trans_le (H _ (le_max_right _ _)),
    fun H Q _ => (min_le_right _ _).trans H⟩

/-- **Melting stops at 0 °C** if the step is not too long. The wet bulb is not warmer than the air in the program's
approximation up to about 28 °C. -/
theorem stops_at_zero (hh : 0 ≤ h) (hγ : 0 < γ) (hy : 0 ≤ y) (hxy : x ≤ y) (hc : h * (1 + x / 2) ≤ 1) (hQ : 0 ≤ Q) :
    0 ≤ y - min Q (phaseLimit h γ x) / γ := by
  refine (stops_at_zero_iff hγ hy).2 ?_ Q hQ
  rcases le_total x 0 with hx | hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans hy
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hx hc).trans hxy

/-- **The condition is needed** where the wet bulb has the temperature of the air, and for freezing rain. -/
theorem stops_at_zero_iff_of_eq (hh : 0 ≤ h) (hγ : 0 < γ) (hx : 0 < x) :
    (∀ Q, 0 ≤ Q → 0 ≤ x - min Q (phaseLimit h γ x) / γ) ↔ h * (1 + x / 2) ≤ 1 := by
  rw [stops_at_zero_iff hγ hx.le, abs_of_nonneg (by positivity), mul_le_iff_le_one_right hx]

/-- **Freezing of cloud liquid stops at the threshold**: it warms the air by at most the distance to it. -/
theorem homogeneous_le (hγ : 0 < γ) : min Q (homogeneousLimit γ d) / γ ≤ max d 0 := by
  rw [div_le_iff₀ hγ, max_mul_of_nonneg _ _ hγ.le, zero_mul]
  exact min_le_right _ _

end Bjerknes.Physics

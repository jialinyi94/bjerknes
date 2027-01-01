module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Melting and freezing in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) limits how much ice and snow melts in a step (4.12), how much rain
freezes again after it has partly melted (4.13), and how much cloud liquid freezes below -38 °C (4.14). Melting takes
heat from the air and freezing gives heat to it. Does the temperature pass the point where the process should stop?

* `share_add`, `share_mem`: ice and snow melt in proportion to their amounts. Together they melt the smaller of the
  limit and what there is, and neither loses more than there is of it.
* `stops_at_zero`: melting does not cool the air below 0 °C, and partly melted rain that freezes does not warm it above
  0 °C, if `h * (1 + x / 2) ≤ 1`. Here `h` is the time step divided by 7200 s, and `x` is how far the temperature is from
  0 °C in K; for melting, it is that of the wet bulb, in an approximation.
* `stops_at_zero_iff`: **this condition is needed**, if the air is saturated: without it, enough ice cools the air below
  0 °C in one step.
* `homogeneous_le`: freezing of cloud liquid never warms the air above -38 °C.

With a time step of 900 s the condition holds up to 14 °C, with 1800 s up to 6 °C, and with 3600 s up to 2 °C only. To
pass 0 °C from `x` degrees also takes more than about `3 x` g of ice and snow per kg of air, which includes what falls
into the layer during the step. So we expect this with long time steps and strong snowfall only; whether it occurs in
forecasts was not checked.

Each statement is about one process alone, with constant latent heats and heat capacity and in exact arithmetic. The
program leaves out amounts below 1e-14, and the limiter that follows can only reduce the amounts. The freezing of rain
that has melted completely follows an empirical rate, which is not treated here.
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

/-- **Melting stops at 0 °C.** `y` is the temperature in °C, and `x` is that of the wet bulb. Read with `x = y`, the
temperature below 0 °C, it says the same of freezing rain. -/
theorem stops_at_zero (hh : 0 ≤ h) (hγ : 0 < γ) (hy : 0 ≤ y) (hxy : x ≤ y) (hc : h * (1 + x / 2) ≤ 1) :
    0 ≤ y - min Q (phaseLimit h γ x) / γ := by
  have key : phaseLimit h γ x ≤ y * γ := by
    refine max_le (mul_le_mul_of_nonneg_right ?_ hγ.le) (by positivity)
    rcases le_total x 0 with hx | hx
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans hy
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right hx hc).trans hxy
  rw [sub_nonneg, div_le_iff₀ hγ]
  exact (min_le_right _ _).trans key

/-- **The condition is needed**: where the wet bulb has the temperature of the air, it is equivalent to the statement
that no amount of ice cools the air below 0 °C. -/
theorem stops_at_zero_iff (hh : 0 ≤ h) (hγ : 0 < γ) (hx : 0 < x) :
    (∀ Q, 0 ≤ Q → 0 ≤ x - min Q (phaseLimit h γ x) / γ) ↔ h * (1 + x / 2) ≤ 1 := by
  refine ⟨fun H => ?_, fun hc Q _ => stops_at_zero hh hγ hx.le le_rfl hc⟩
  have h1 := H (phaseLimit h γ x) (le_max_right _ _)
  rw [min_self, sub_nonneg, div_le_iff₀ hγ] at h1
  have h2 := le_of_mul_le_mul_right ((le_max_left _ _).trans h1) hγ
  rw [abs_of_nonneg (by positivity)] at h2
  exact le_of_mul_le_mul_left (by linarith) hx

/-- **Freezing of cloud liquid stops at the threshold**: it warms the air by at most the distance to it. -/
theorem homogeneous_le (hγ : 0 < γ) : min Q (homogeneousLimit γ d) / γ ≤ max d 0 := by
  rw [div_le_iff₀ hγ, max_mul_of_nonneg _ _ hγ.le, zero_mul]
  exact min_le_right _ _

end Bjerknes.Physics

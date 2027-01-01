module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rain that snow and ice collect in the cloud scheme

`CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1), after section 4.9: at or below 0 °C, snow and ice that fall
through rain collect it, and it freezes (`ZPSACR`, `ZPIACR`). The program leaves this out below a place where freezing
began. The sizes of the drops and of the snow particles are distributed as `n * exp (-(a * x))` and `k * exp (-(b *
y))`, per volume of air and per diameter. A drop and a particle with diameters `x` and `y` meet if their centres come
closer than `(x + y) / 2`. The program takes one speed `v` at which they pass each other for all sizes: the difference
of the two mean fall speeds, or an eighth of their sum if that is more. So per volume of air and time, the mass of
rain that is collected is an integral over both diameters (`collected`).
* `collected_eq`: **this integral is the formula in the program, except for the air density.** The collection
  efficiency, the part of the layer with rain and the time step are only factors.

**The air density.** The integral is a mass per volume of air. The program needs a mass per mass of air, so it should
divide by the air density `ρ`. Version 48r1.1 multiplies by it.
* `program_eq`: **so the formula in 48r1.1 is `ρ ^ 2` times what it should be.**

This takes `n` and `k` per volume of air. `sucldp.F90` gives this unit for snow. The program computes `a` and `b` from
the mass of rain and snow per volume of air, and it divides by the density where rain freezes and where snow grows
from vapour. We have proposed a change, https://github.com/ecmwf-ifs/openifs/pull/38; ECMWF has not answered yet.
There, `CLOUDSC` was run with made-up rain and snow and compared with the same integral, computed in Python: with the
change they agree.

That one speed for all sizes, or the efficiencies, describe nature is not claimed.
-/

@[expose] public section

namespace Bjerknes.Physics

open MeasureTheory Set Real

variable {a b : ℝ}

private theorem integral_pow_exp (n : ℕ) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ n * exp (-(a * x)) = n.factorial / a ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := a) (by positivity) ha
  simp only [add_sub_cancel_right, rpow_natCast] at h
  rw [h, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

private theorem pow_exp_integrableOn (n : ℕ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ n * exp (-(a * x))) (Ioi 0) :=
  .of_integral_ne_zero (by rw [integral_pow_exp n ha]; positivity)

/-- The mass of rain that is collected per volume of air and time: the area in which a drop and a particle meet, times
their speed `v`, times the mass of the drop, for all drops and particles. `w` is the density of water. -/
noncomputable def collected (w v n k a b : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
    π / 4 * (x + y) ^ 2 * v * (w * (π / 6 * x ^ 3)) * (n * exp (-(a * x))) * (k * exp (-(b * y)))

/-- `ZFAC * ZFALLDIFF * ((0.5 * ZRAT + 2) * ZRAT + 5) / ZLAMR ** 3` without the collection efficiency, and with `r` in
place of `ZRHO`. `w` is `RDENSWAT`, `n` is `ZN0R`, `k` is `ZN0S`, `a` is `ZLAMR` and `b` is `ZLAMS`, or those for
ice. -/
noncomputable def programCollected (r w v n k a b : ℝ) : ℝ :=
  π * π * w * r * n * k / (b * a ^ 3) * v * ((0.5 * (a / b) + 2) * (a / b) + 5) / a ^ 3

/-- **The integral over both diameters is the formula in the program without the air density.** -/
theorem collected_eq (w v n k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    collected w v n k a b = programCollected 1 w v n k a b := by
  have inner (x : ℝ) : ∫ y in Ioi (0 : ℝ),
      π / 4 * (x + y) ^ 2 * v * (w * (π / 6 * x ^ 3)) * (n * exp (-(a * x))) * (k * exp (-(b * y)))
      = π ^ 2 / 24 * w * v * n * k *
        (1 / b * (x ^ 5 * exp (-(a * x))) + 2 / b ^ 2 * (x ^ 4 * exp (-(a * x)))
          + 2 / b ^ 3 * (x ^ 3 * exp (-(a * x)))) := by
    have e (y : ℝ) :
        π / 4 * (x + y) ^ 2 * v * (w * (π / 6 * x ^ 3)) * (n * exp (-(a * x))) * (k * exp (-(b * y)))
        = π ^ 2 / 24 * w * v * n * k * (x ^ 3 * exp (-(a * x))) *
          (x ^ 2 * (y ^ 0 * exp (-(b * y))) + 2 * x * (y ^ 1 * exp (-(b * y))) + y ^ 2 * exp (-(b * y))) := by ring
    simp_rw [e]
    rw [integral_const_mul, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_pow_exp 0 hb,
      integral_pow_exp 1 hb, integral_pow_exp 2 hb]
    · simp only [Nat.factorial]; push_cast; ring
    · exact (pow_exp_integrableOn 0 hb).const_mul _
    · exact (pow_exp_integrableOn 1 hb).const_mul _
    · exact ((pow_exp_integrableOn 0 hb).const_mul _).add ((pow_exp_integrableOn 1 hb).const_mul _)
    · exact pow_exp_integrableOn 2 hb
  simp_rw [collected, programCollected, inner]
  rw [integral_const_mul, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_exp 5 ha, integral_pow_exp 4 ha, integral_pow_exp 3 ha]
  · simp only [Nat.factorial]; push_cast; field_simp; ring
  · exact (pow_exp_integrableOn 5 ha).const_mul _
  · exact (pow_exp_integrableOn 4 ha).const_mul _
  · exact ((pow_exp_integrableOn 5 ha).const_mul _).add ((pow_exp_integrableOn 4 ha).const_mul _)
  · exact (pow_exp_integrableOn 3 ha).const_mul _

/-- **The formula in 48r1.1 is the square of the air density times the collected mass per mass of air.** -/
theorem program_eq {ρ : ℝ} (w v n k : ℝ) (ha : 0 < a) (hb : 0 < b) (hρ : ρ ≠ 0) :
    programCollected ρ w v n k a b = ρ ^ 2 * (collected w v n k a b / ρ) := by
  rw [collected_eq w v n k ha hb, programCollected, programCollected]
  field_simp

end Bjerknes.Physics

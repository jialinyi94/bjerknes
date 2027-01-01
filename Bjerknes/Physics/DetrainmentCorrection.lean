module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The correction of detrained cloud water against negative humidity

The updraught hands cloud water to the layers of the cloud (`PLUDE`, the sum of liquid and ice), and the vapour of the
layer pays for it. `CUMASTRN` (`arpifs/phys_ec/cumastrn.F90`, CY48R1.1) estimates the humidity after convection. Where
this is negative above the cloud base, it changes `PLUDE`.

* `humidityEstimate_present`: the program adds the missing water to `PLUDE`, and **this makes the estimate lower, not
  higher**.
* `present_lost`: liquid and ice together grow by less than `PLUDE`, so **water is lost**. `present_lost_le`: this is
  at most half of what the updraught hands over.
* `proposed_add`, `humidityEstimate_proposed`: with the change proposed in ecmwf-ifs/openifs#39, liquid and ice stay
  equal to `PLUDE`, and the estimate rises to zero, or as far as leaving out the detrainment takes it.

These are statements about one layer and about the estimate of the program. The humidity after the implicit solution
is another one (`ConvectionColumn`). How often the correction acts is not treated. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

variable {K : Type*} [Field K] [LinearOrder K]

/-- `PQEN + ZMFA`: the estimate of the humidity after convection. `q` is the humidity before it, which already contains
the rates of change from the earlier processes. `s` is the rest of `ZMFA` before the multiplication by `ZDZ`: the
differences of the fluxes, `+ ZDMFUP` and `- PSNDE`. `d` is the detrainment, and `z` is `ZDZ`, the time step divided by
the mass of the layer. -/
def humidityEstimate (q s z d : K) : K := q + (s - d) * z

/-- `ZFAC`: the missing water, at most the detrainment. -/
def missing (q s z d : K) : K := min (-humidityEstimate q s z d / z) d

/-- `PLUDELI` after the correction in the program. `x` is the liquid or the ice, `d` the detrainment before the
correction, and `f` is `ZFAC`. The detrainment itself becomes `d + f`. -/
def presentPart (d f x : K) : K := x + f * x / (d + f)

/-- `PLUDELI` after the proposed correction. The detrainment itself becomes `d - f`. -/
def proposedPart (d f x : K) : K := (1 - f / d) * x

variable {q s z d f : K}

omit [LinearOrder K] in
/-- **What the vapour pays and the cloud does not receive**, for liquid `x` and ice `y`. -/
theorem present_lost {x y : K} (hd : x + y = d) (h : d + f ≠ 0) :
    d + f - (presentPart d f x + presentPart d f y) = f ^ 2 / (d + f) := by
  subst hd
  unfold presentPart
  field_simp
  ring

omit [LinearOrder K] in
theorem proposed_add {x y : K} (hd : x + y = d) (h : d ≠ 0) :
    proposedPart d f x + proposedPart d f y = d - f := by
  subst hd
  unfold proposedPart
  field_simp

variable [IsStrictOrderedRing K]

theorem missing_pos (hz : 0 < z) (hd : 0 < d) (h : humidityEstimate q s z d < 0) : 0 < missing q s z d :=
  lt_min (div_pos (neg_pos.2 h) hz) hd

omit [IsStrictOrderedRing K] in
theorem missing_le : missing q s z d ≤ d := min_le_right _ _

/-- With `missing_pos` and `missing_le` this holds for the amount that the program adds. -/
theorem present_lost_le (hd : 0 < d) (hf : 0 ≤ f) (h : f ≤ d) : f ^ 2 / (d + f) ≤ d / 2 := by
  rw [div_le_div_iff₀ (by linarith) two_pos]
  nlinarith

/-- **The present correction lowers the estimate that it is meant to raise.** -/
theorem humidityEstimate_present (hz : 0 < z) (hd : 0 < d) (h : humidityEstimate q s z d < 0) :
    humidityEstimate q s z (d + missing q s z d) < humidityEstimate q s z d := by
  have := mul_pos (missing_pos hz hd h) hz
  unfold humidityEstimate at *
  linarith

/-- **Where the estimate is negative, the proposed correction raises it to zero**, or to the value without detrainment
if that is negative. -/
theorem humidityEstimate_proposed (hz : 0 < z) :
    humidityEstimate q s z (d - missing q s z d) = min 0 (humidityEstimate q s z 0) := by
  have h : humidityEstimate q s z (d - missing q s z d) = humidityEstimate q s z d + missing q s z d * z := by
    unfold humidityEstimate; ring
  rw [h, missing, min_mul_of_nonneg _ _ hz.le, div_mul_cancel₀ _ hz.ne', ← min_add_add_left, add_neg_cancel]
  congr 1
  unfold humidityEstimate; ring

end Bjerknes.Physics

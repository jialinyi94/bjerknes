module

public import Bjerknes.Physics.CloudConversion
public import Bjerknes.Physics.Saturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Precipitation in the updraught

In `CUASCN` (`arpifs/phys_ec/cuascn.F90`, CY48R1.1) cloud water becomes precipitation if there is more than 0.3 g/kg,
and the draught carries a part of the precipitation on. `D` is the rate over the whole layer: `formation` for the
first and `fallout` for the second.

* `remaining_deriv`: **the program uses the exact solution of a linear equation**, in which water comes in at a
  constant rate and goes at a rate in proportion to what there is.
* `remaining_mem`: it lies between zero and the water without the loss. So the limits of the program on this do not
  act, if cloud water did not evaporate (`cloudWater_eq`, `carried_eq`).
* `cloudWater_add`: **cloud water and new precipitation together are the water that there was.** Above 5 g/kg
  (`Z_CLDMAX`) all cloud water becomes precipitation at once.

The precipitation that the draught does not carry on is not lost: `PDMFUP` has all that is new, and `CUFLXN` lets it
fall. The rates are empirical; this file says nothing about how good they are. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Real

/-! ### Cloud water and precipitation in a layer -/

/-- `ZLNEW` before the limits, for a part `s` of the way through the layer. `a` is the cloud water from below, `c` what
condenses in the layer, and `D` the rate at which cloud water becomes precipitation (`ZD`). -/
noncomputable def remaining (a c D s : ℝ) : ℝ := a * exp (-(D * s)) + c / D * (1 - exp (-(D * s)))

/-- `PLU`: the cloud water that stays. `top` is `Z_CLDMAX`. -/
noncomputable def cloudWater (top a c D : ℝ) : ℝ := min top (max 0 (min (a + c) (remaining a c D 1)))

/-- `ZPRECIP`: the new precipitation. -/
noncomputable def newPrecipitation (top a c D : ℝ) : ℝ := max 0 (a + c - cloudWater top a c D)

variable {top a c D : ℝ}

theorem remaining_zero : remaining a c D 0 = a := by simp [remaining]

theorem remaining_deriv (hD : D ≠ 0) (s : ℝ) : HasDerivAt (remaining a c D) (c - D * remaining a c D s) s := by
  have h : HasDerivAt (fun s => exp (-(D * s))) (exp (-(D * s)) * -(D * 1)) s :=
    ((hasDerivAt_id s).const_mul D).neg.exp
  refine ((h.const_mul a).add ((h.const_sub 1).const_mul (c / D))).congr_deriv ?_
  unfold remaining
  field_simp
  ring

theorem remaining_mem (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 < D) : 0 ≤ remaining a c D 1 ∧ remaining a c D 1 ≤ a + c := by
  have h0 := exp_pos (-D)
  have h1 : exp (-D) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h2 := add_one_le_exp (-D)
  have h3 : c / D * (1 - exp (-D)) ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have h4 : 0 ≤ c / D * (1 - exp (-D)) := mul_nonneg (div_nonneg hc hD.le) (by linarith)
  rw [remaining, mul_one]
  constructor
  · have := mul_nonneg ha h0.le
    linarith
  · have := mul_le_of_le_one_right ha h1
    linarith

theorem cloudWater_mem (ht : 0 ≤ top) (h : 0 ≤ a + c) :
    0 ≤ cloudWater top a c D ∧ cloudWater top a c D ≤ min top (a + c) :=
  ⟨le_min ht (le_max_left _ _), min_le_min_left _ (max_le h (min_le_left _ _))⟩

theorem cloudWater_eq (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 < D) (h : remaining a c D 1 ≤ top) :
    cloudWater top a c D = remaining a c D 1 := by
  have ⟨h0, h1⟩ := remaining_mem ha hc hD
  rw [cloudWater, min_eq_right h1, max_eq_right h0, min_eq_right h]

theorem cloudWater_add (ht : 0 ≤ top) (h : 0 ≤ a + c) :
    cloudWater top a c D + newPrecipitation top a c D = a + c := by
  have := ((cloudWater_mem (D := D) ht h).2).trans (min_le_right _ _)
  rw [newPrecipitation, max_eq_right (by linarith)]
  ring

/-! ### Rates and freezing -/

/-- `Z_CBF`: ice makes precipitation form faster (Bergeron and Findeisen). The program lets this begin at -5 °C, and it
no longer grows below -38 °C. -/
noncomputable def iceFactor (T : ℝ) : ℝ := 1 + 1 / 2 * √(min 33 (max (268.16 - T) 0))

/-- `ZD` for the cloud water `l`. `c` is `RPRCON`, `dφ` the difference of the geopotential, and `k` the kinetic energy
at the lower level. -/
noncomputable def formation (c g dφ k T l : ℝ) : ℝ :=
  aggregation (c / g / (3 / 4 * min 15 √(2 * max (1 / 2) k)) * (1 + 0.3 * liquidPart 38 T) * iceFactor T)
    (3e-4 / iceFactor T) l * dφ

/-- `ZD` for the precipitation `r` in the draught: how fast it falls over how fast the draught rises. `f` is the liquid
part, and ice falls half as fast. `k` is the kinetic energy at the upper level. -/
noncomputable def fallout (f k r : ℝ) : ℝ :=
  (f * (21.18 * r ^ (0.2 : ℝ)) + (1 - f) * (1 / 2 * (21.18 * r ^ (0.2 : ℝ)))) / min 15 √(2 * max 0.1 k)

/-- `PLRAIN`: the precipitation that the draught carries on. `a` comes from below, and `c` is new. -/
noncomputable def carried (a c D : ℝ) : ℝ := max 0 (min (a + c) (remaining a c D 1))

/-- `PLGLAC`: how much freezes, for one unit of the mass flux `m`. `l` is the cloud water before the condensation, `T'`
the temperature of the draught at the lower level, `Te` that of the air around, and `P` the precipitation that formed in
the layer below. With `LSCVLIQ` the first part is left out for shallow convection. -/
noncomputable def draughtFreezing (l T T' Te P m : ℝ) : ℝ :=
  l * (liquidPart 38 T' - liquidPart 38 T) + if Te ≤ 273.16 then liquidPart 38 Te * P / m else 0

theorem one_le_iceFactor (T : ℝ) : 1 ≤ iceFactor T := by
  have := Real.sqrt_nonneg (min 33 (max (268.16 - T) 0))
  unfold iceFactor
  linarith

theorem fallout_pos {f k r : ℝ} (h0 : 0 ≤ f) (hr : 0 < r) : 0 < fallout f k r := by
  have h := rpow_pos_of_pos hr (0.2 : ℝ)
  refine div_pos ?_ (lt_min (by norm_num) (Real.sqrt_pos.2 ?_))
  · nlinarith [mul_nonneg h0 h.le]
  · have := le_max_left (0.1 : ℝ) k
    linarith

/-- If the draught gets colder on the way up, nothing melts. -/
theorem draughtFreezing_nonneg {l T T' Te P m : ℝ} (hl : 0 ≤ l) (h : T ≤ T') (hP : 0 ≤ P) (hm : 0 ≤ m) :
    0 ≤ draughtFreezing l T T' Te P m := by
  have h1 := mul_nonneg hl (sub_nonneg.2 (liquidPart_mono (w := 38) (by norm_num) h))
  have h2 := div_nonneg (mul_nonneg (liquidPart_mem 38 Te).1 hP) hm
  unfold draughtFreezing
  split_ifs <;> linarith

theorem carried_eq (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 < D) : carried a c D = remaining a c D 1 := by
  have ⟨h0, h1⟩ := remaining_mem ha hc hD
  rw [carried, min_eq_right h1, max_eq_right h0]

end Bjerknes.Physics

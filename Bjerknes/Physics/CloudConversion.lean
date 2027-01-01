module

public import Bjerknes.Physics.PowerLaw
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cloud water that becomes rain or snow in the cloud scheme

In `CLOUDSC` (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1) cloud droplets merge into rain (4.3, with the default setting
`IWARMRAIN = 3`), rain collects droplets (4.3), ice crystals merge into snow (4.8), and snow collects droplets (4.9).
Each process gives a number `r` to the implicit solve, which alone would leave `q / (1 + r)` of the amount `q`
(`left`). So none of them alone uses up the cloud water (`left_pos`).

**Droplets that merge.** The rate is that of Khairoutdinov and Kogan (2000): the droplets `q`, per kg of cloudy air,
decrease by `c * q ^ (p + 1)` per second, with `p` = 1.47. The program takes `r = c * t * q ^ p` for the step `t`,
with the `q` from the start of the scheme.
* `exactLeft_hasDerivAt`, `exactLeft_zero`: the exact solution of this equation.
* `left_le_exactLeft`: **the program never leaves more droplets than the exact solution**, so this process alone never
  makes too little rain. This needs `p ≥ 1`. For a rate proportional to the amount, as for snow that collects
  droplets, it is the other way round (`exp_le_left`).
* `exactLeft_le`: with the exact solution, more droplets at the start leave more at the end. With the program this
  holds only as long as `(p - 1) * r` is at most 1 (`left_strictMonoOn`). **Beyond that, more droplets at the start
  leave less at the end** (`left_strictAntiOn`).

Over the sea and with a time step of 3600 s this begins at about 4 g of droplets per kg of cloudy air, and with 900 s
at about 11 g. This is much for a cloud. At 1 g and 3600 s the program leaves 79.5 % and the exact solution 80.4 %.

**Limited rates.**
* `aggregation_mem`: the number for ice that becomes snow is at most the time step divided by 1000 s. The program
  limits the number for snow that collects droplets to 1.
* `le_left`: if `r` is at most `R`, at least `q / (1 + R)` is left. So snow alone collects at most half of the
  droplets in a step, and in a step of 3600 s the merging of crystals alone leaves at least `1 / (1 + 3.6)` of the
  ice.

**Rain that collects droplets.** With the default `IRAINACC = 1` the rate has the same form, with `p` = 0.15 and a
factor `c` that grows with the rain. The program takes the rain from the start of the scheme, as the mean of the layer
and the one above. For a fixed amount of rain:
* `exactLeft_le_left`: **the program never leaves fewer droplets than the exact solution**, so it does not collect too
  many. This is the opposite of merging, because `p` is less than 1 here. If the rain decreases during the step, for
  example because it falls out of the layer, the program can collect too many. This is not proved here.
* `left_strictMonoOn_of_le`: more droplets at the start leave more at the end, whatever the amounts.

Each statement is about one process alone, without what the other processes add or remove in the step, and in exact
arithmetic. That the rates describe nature is not claimed.
-/

@[expose] public section

namespace Bjerknes.Physics

open Set Real

/-- What the implicit solve leaves of `q` when one process alone removes it, with the number `r` in `ZSOLQB`. -/
noncomputable def left (r q : ℝ) : ℝ := q / (1 + r)

/-- The exact solution at time `t` of `q' = - c * q ^ (p + 1)`, from `q`. -/
noncomputable def exactLeft (p c q t : ℝ) : ℝ := powerLaw (-p) (-c) q t

/-- `ZSNOWAUT` in 4.8: `z` is the time step divided by 1000 s, times a factor that decreases with cooling, and `l` is
the critical amount `RLCRITSNOW`. `q` is the ice per kg of cloudy air, after growth and what falls in from above. -/
noncomputable def aggregation (z l q : ℝ) : ℝ := z * (1 - exp (-(q / l) ^ 2))

variable {p c q q' t r R z l : ℝ}

theorem left_pos (hq : 0 < q) (hr : 0 ≤ r) : 0 < left r q := div_pos hq (by linarith)

/-- If the number is at most `R`, at least `q / (1 + R)` is left. -/
theorem le_left (hq : 0 ≤ q) (hr : 0 ≤ r) (h : r ≤ R) : q / (1 + R) ≤ left r q :=
  div_le_div_of_nonneg_left hq (by linarith) (by linarith)

/-- For a rate proportional to the amount, the exact solution `q * exp (-r)` leaves less than the program. -/
theorem exp_le_left (hq : 0 ≤ q) (hr : 0 ≤ r) : q * exp (-r) ≤ left r q := by
  rw [left, div_eq_mul_inv, exp_neg]
  gcongr
  linarith [add_one_le_exp r]

theorem aggregation_mem (hz : 0 ≤ z) : 0 ≤ aggregation z l q ∧ aggregation z l q ≤ z := by
  have h : exp (-(q / l) ^ 2) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  exact ⟨mul_nonneg hz (by linarith), mul_le_of_le_one_right hz (by linarith [exp_pos (-(q / l) ^ 2)])⟩

private theorem exactLeft_eq : exactLeft p c q t = (q ^ (-p) + p * c * t) ^ (-p⁻¹) := by
  rw [exactLeft, powerLaw, neg_mul_neg, inv_neg]

private theorem base_pos (hp : 0 < p) (hc : 0 ≤ c) (hq : 0 < q) (ht : 0 ≤ t) : 0 < q ^ (-p) + p * c * t :=
  add_pos_of_pos_of_nonneg (rpow_pos_of_pos hq _) (by positivity)

theorem exactLeft_zero (hp : 0 < p) (hq : 0 < q) : exactLeft p c q 0 = q := powerLaw_zero (by linarith) hq.le

/-- **`exactLeft` solves the equation.** -/
theorem exactLeft_hasDerivAt (hp : 0 < p) (hc : 0 ≤ c) (hq : 0 < q) (ht : 0 ≤ t) :
    HasDerivAt (exactLeft p c q) (-(c * exactLeft p c q t ^ (p + 1))) t := by
  have h := powerLaw_hasDerivAt (s := -p) (a := -c) (by linarith) (by simpa using base_pos hp hc hq ht)
  rwa [sub_neg_eq_add, add_comm 1 p, neg_mul] at h

private theorem left_rpow_neg (hq : 0 < q) (hr : 0 ≤ r) : left r q ^ (-p) = (1 + r) ^ p / q ^ p := by
  rw [rpow_neg (left_pos hq hr).le, left, div_rpow hq.le (by linarith), inv_div]

/-- With the exact solution, more at the start leaves more. -/
theorem exactLeft_le (hp : 0 < p) (hc : 0 ≤ c) (hq : 0 < q) (h : q ≤ q') (ht : 0 ≤ t) :
    exactLeft p c q t ≤ exactLeft p c q' t := by
  rw [exactLeft_eq, exactLeft_eq]
  exact rpow_le_rpow_of_nonpos (base_pos hp hc (hq.trans_le h) ht)
    (by gcongr ?_ + _; exact rpow_le_rpow_of_nonpos hq h (by linarith)) (by simpa using hp.le)

/-- **The program never leaves more than the exact solution.** -/
theorem left_le_exactLeft (hp : 1 ≤ p) (hc : 0 ≤ c) (hq : 0 < q) (ht : 0 ≤ t) :
    left (c * t * q ^ p) q ≤ exactLeft p c q t := by
  have p0 : 0 < p := by linarith
  have b := base_pos p0 hc hq ht
  have r0 : 0 ≤ c * t * q ^ p := by positivity
  have l0 : 0 < left (c * t * q ^ p) q := left_pos hq r0
  have key : q ^ (-p) + p * c * t ≤ left (c * t * q ^ p) q ^ (-p) := by
    have h := one_add_mul_self_le_rpow_one_add (s := c * t * q ^ p) (by linarith) hp
    rw [left_rpow_neg hq r0, le_div_iff₀ (by positivity), rpow_neg hq.le, add_mul, inv_mul_cancel₀ (by positivity)]
    linarith
  calc left (c * t * q ^ p) q = (left (c * t * q ^ p) q ^ (-p)) ^ (-p⁻¹) := by
        rw [← rpow_mul l0.le, neg_mul_neg, mul_inv_cancel₀ p0.ne', rpow_one]
    _ ≤ exactLeft p c q t := exactLeft_eq ▸ rpow_le_rpow_of_nonpos b key (by simpa using p0.le)

private theorem left_hasDerivAt (hc : 0 ≤ c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => left (c * x ^ p) x) ((1 - (p - 1) * (c * x ^ p)) / (1 + c * x ^ p) ^ 2) x := by
  have n : 1 + c * x ^ p ≠ 0 := by positivity
  have e : x ^ p = x * x ^ (p - 1) := by rw [rpow_sub_one hx.ne']; field_simp
  refine ((hasDerivAt_id x).div (((hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul c).const_add 1) n).congr_deriv ?_
  congr 1
  rw [e, id]
  ring

/-- **For `p` up to 1 the program never leaves less than the exact solution.** -/
theorem exactLeft_le_left (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c) (hq : 0 < q) (ht : 0 ≤ t) :
    exactLeft p c q t ≤ left (c * t * q ^ p) q := by
  have r0 : 0 ≤ c * t * q ^ p := by positivity
  have l0 : 0 < left (c * t * q ^ p) q := left_pos hq r0
  have key : left (c * t * q ^ p) q ^ (-p) ≤ q ^ (-p) + p * c * t := by
    have h := rpow_one_add_le_one_add_mul_self (s := c * t * q ^ p) (by linarith) hp.le hp'
    rw [left_rpow_neg hq r0, div_le_iff₀ (by positivity), rpow_neg hq.le, add_mul, inv_mul_cancel₀ (by positivity)]
    linarith
  calc exactLeft p c q t = (q ^ (-p) + p * c * t) ^ (-p⁻¹) := exactLeft_eq
    _ ≤ (left (c * t * q ^ p) q ^ (-p)) ^ (-p⁻¹) :=
        rpow_le_rpow_of_nonpos (rpow_pos_of_pos l0 _) key (by simpa using hp.le)
    _ = left (c * t * q ^ p) q := by rw [← rpow_mul l0.le, neg_mul_neg, mul_inv_cancel₀ hp.ne', rpow_one]

/-- With the program and `p` up to 1, more droplets at the start always leave more at the end.
`c` contains the time step. -/
theorem left_strictMonoOn_of_le (hp : p ≤ 1) (hc : 0 ≤ c) : StrictMonoOn (fun x => left (c * x ^ p) x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (left_hasDerivAt hc hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have x0 : 0 < x := hx
  rw [(left_hasDerivAt hc x0).deriv]
  have : (p - 1) * (c * x ^ p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact div_pos (by linarith) (by positivity)

/-- With the program, more droplets at the start leave more at the end, up to an amount `q` for which `(p - 1) * r` is
at most 1. `c` contains the time step. -/
theorem left_strictMonoOn (hp : 1 < p) (hc : 0 < c) (h : (p - 1) * (c * q ^ p) ≤ 1) :
    StrictMonoOn (fun x => left (c * x ^ p) x) (Ioc 0 q) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
    (fun x hx => (left_hasDerivAt hc.le hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  have x0 := hx.1
  rw [(left_hasDerivAt hc.le x0).deriv]
  have l : x ^ p < q ^ p := rpow_lt_rpow x0.le hx.2 (by linarith)
  have : (p - 1) * (c * x ^ p) < (p - 1) * (c * q ^ p) := by
    have := sub_pos.2 hp
    gcongr
  exact div_pos (by linarith) (by positivity)

/-- **With the program, more droplets at the start leave less at the end**, from an amount `q` on for which
`(p - 1) * r` is at least 1. `c` contains the time step. -/
theorem left_strictAntiOn (hp : 1 < p) (hc : 0 < c) (hq : 0 < q) (h : 1 ≤ (p - 1) * (c * q ^ p)) :
    StrictAntiOn (fun x => left (c * x ^ p) x) (Ici q) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici q)
    (fun x hx => (left_hasDerivAt hc.le (hq.trans_le hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have x0 : 0 < x := hq.trans hx
  rw [(left_hasDerivAt hc.le x0).deriv]
  have l : q ^ p < x ^ p := rpow_lt_rpow hq.le hx (by linarith)
  have : (p - 1) * (c * q ^ p) < (p - 1) * (c * x ^ p) := by
    have := sub_pos.2 hp
    gcongr
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

end Bjerknes.Physics

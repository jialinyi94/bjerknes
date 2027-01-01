module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water and heat that convection moves in a column

`CUDTDQN` and `CUBIDIAG` (`arpifs/phys_ec`, CY48R1.1) compute how the mass flux scheme changes the humidity and the
temperature of a column, with the defaults `RMFSOLTQ = 1`, `RMFSOLRHS = 0` and `RMFADVW = 0`. Here the layers are `0,
…, n - 1` from the one above the top of the cloud (`KCTOP - 1`) down to the ground, and level `k` is the upper
boundary of layer `k`.

Draughts carry water up or down, and the air around them sinks or rises to make up for it. For the humidity of this
air at level `k`, the program takes that of the layer above after the step, plus the difference between the level and
that layer before it. The difference is a part of `carried`. So each layer has one equation, in which only the layer
above also occurs, and the program solves them from the top down (`new`).
* `new_eq`: **the solution changes each layer by what crosses its two boundaries, less what leaves the vapour in it.**
* `column_new`: **so the column loses exactly what leaves the vapour in its layers.** The implicit solution loses
  nothing.
* `column_precip`: **this is the cloud water, rain and snow that the draughts hand over, and the convective
  precipitation at the ground.** That the cloud scheme receives the same amount is not treated.
* `new_nonneg`: **if the net mass flux is nowhere downward and no right-hand side is negative, no new value is
  negative.** With a downward net flux this can fail, see the examples. `CUFLXN` scales the downdraught to at most 98
  % of the updraught, apart from a tiny tolerance. `CUMASTRN` can change it once more at its top, and that the
  condition still holds then is not proved.

That the right-hand sides are not negative is assumed, not proved. The temperature has equations of the same form:
with `cp * T` for the humidity, static energy for the carried water, and the heating, negative, for the loss. The
program adds `1e-35` to each divisor, and sets precipitation up to `1e-12` kg per m² and s to zero; both are left out
here. In the lowest layer it subtracts only the precipitation; we read from the code that the draughts hand over
nothing there. How the draughts are computed is not treated.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K]

/-- What the mass flux scheme hands to the solver, for one quantity `q`. -/
structure ConvectionColumn (K : Type*) where
  /-- Mass of a layer per area, `(PAPH(JK+1) - PAPH(JK)) / RG`. -/
  mass : ℕ → K
  /-- Net upward mass flux of the draughts at a level, `PMFU + PMFD`. -/
  flux : ℕ → K
  /-- The upward flux of `q` at a level without the part `flux k * new (k - 1)`: `ZMFUQ + ZMFDQ + PMFUL`, as they are
  after section 2.0 of `CUDTDQN`. -/
  carried : ℕ → K
  /-- What leaves `q` in a layer per area and time, `PLUDE + PDMFUP + PSNDE(1) + PSNDE(2)`. -/
  loss : ℕ → K
  /-- The value before convection, `PQEN`. -/
  old : ℕ → K

namespace ConvectionColumn

variable (c : ConvectionColumn K) (dt : K)

/-- The right-hand side, `ZDQDT` in section 3.2. -/
def rhs (k : ℕ) : K := c.old k + dt / c.mass k * (c.carried (k + 1) - c.carried k - c.loss k)

/-- The diagonal, `ZB`. -/
def diag (k : ℕ) : K := 1 + dt / c.mass k * c.flux (k + 1)

/-- The values after the step, as `CUBIDIAG` computes them from the top down. -/
def new : ℕ → K
  | 0 => c.rhs dt 0 / c.diag dt 0
  | k + 1 => (c.rhs dt (k + 1) + dt / c.mass (k + 1) * c.flux (k + 1) * new k) / c.diag dt (k + 1)

/-- The upward flux of `q` at a level, with the part that depends on the values after the step. -/
def total : ℕ → K
  | 0 => c.carried 0
  | k + 1 => c.carried (k + 1) - c.flux (k + 1) * c.new dt k

variable {c dt}

/-- **Each layer changes by what crosses its boundaries, less what leaves `q` in it.** -/
theorem new_eq {k : ℕ} (hm : c.mass k ≠ 0) (hd : c.diag dt k ≠ 0) :
    c.mass k * (c.new dt k - c.old k) = dt * (c.total dt (k + 1) - c.total dt k - c.loss k) := by
  have key : c.new dt k * c.diag dt k = c.rhs dt k + dt / c.mass k * (c.carried k - c.total dt k) := by
    cases k <;> rw [new, div_mul_cancel₀ _ hd, total] <;> ring
  rw [diag, rhs] at key
  rw [total]
  field_simp at key
  linear_combination key

/-- **The column loses exactly what leaves `q` in its layers**, if nothing crosses its top and the ground. -/
theorem column_new {n : ℕ} (hm : ∀ k < n, c.mass k ≠ 0) (hd : ∀ k < n, c.diag dt k ≠ 0) (htop : c.carried 0 = 0)
    (hground : c.carried n = 0) (hflux : c.flux n = 0) :
    ∑ k ∈ range n, c.mass k * (c.new dt k - c.old k) = -(dt * ∑ k ∈ range n, c.loss k) := by
  have h0 : c.total dt 0 = 0 := htop
  have hn : c.total dt n = 0 := by cases n <;> simp [total, *]
  rw [sum_congr rfl fun k hk => new_eq (hm k (mem_range.1 hk)) (hd k (mem_range.1 hk)), ← mul_sum, sum_sub_distrib,
    sum_range_sub, h0, hn]
  ring

/-- **The column loses what the draughts hand over and what falls on the ground.** `given` is
`PLUDE + PSNDE(1) + PSNDE(2)`, and `rain` is the convective precipitation at a level,
`PMFLXR + PMFLXS`. Its differences are `PDMFUP`. -/
theorem column_precip {n : ℕ} {given rain : ℕ → K} (hm : ∀ k < n, c.mass k ≠ 0) (hd : ∀ k < n, c.diag dt k ≠ 0)
    (htop : c.carried 0 = 0) (hground : c.carried n = 0) (hflux : c.flux n = 0) (hrain : rain 0 = 0)
    (hloss : ∀ k < n, c.loss k = given k + (rain (k + 1) - rain k)) :
    ∑ k ∈ range n, c.mass k * (c.new dt k - c.old k) = -(dt * (∑ k ∈ range n, given k + rain n)) := by
  rw [column_new hm hd htop hground hflux, sum_congr rfl fun k hk => hloss k (mem_range.1 hk), sum_add_distrib,
    sum_range_sub, hrain, sub_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem one_le_diag {k : ℕ} (hdt : 0 ≤ dt) (hm : 0 < c.mass k) (hf : 0 ≤ c.flux (k + 1)) : 1 ≤ c.diag dt k :=
  le_add_of_nonneg_right (by positivity)

/-- **With a net upward mass flux, right-hand sides that are not negative give values that are not negative.** -/
theorem new_nonneg {n : ℕ} (hdt : 0 ≤ dt) (hm : ∀ k < n, 0 < c.mass k) (hf : ∀ k ≤ n, 0 ≤ c.flux k)
    (hr : ∀ k < n, 0 ≤ c.rhs dt k) {k : ℕ} (hk : k < n) : 0 ≤ c.new dt k := by
  have hd {k : ℕ} (hk : k < n) : 0 ≤ c.diag dt k :=
    zero_le_one.trans (one_le_diag hdt (hm k hk) (hf (k + 1) hk))
  induction k with
  | zero => exact div_nonneg (hr 0 hk) (hd hk)
  | succ k ih =>
    have := ih (by omega); have := hm _ hk; have := hf _ hk.le; have := hr _ hk
    exact div_nonneg (by positivity) (hd hk)

end ConvectionColumn

end Bjerknes.Physics

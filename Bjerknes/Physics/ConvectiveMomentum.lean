module

public import Bjerknes.Physics.ConvectionColumn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The wind that convection changes, and the heat from its friction

`CUDUDV` (`arpifs/phys_ec/cududv.F90`, CY48R1.1) computes how the draughts change the wind, one component at a time,
with the defaults `RMFSOLUV = 1`, `RMFSOLRHS = 0` and `RMFADVW = 0` and without stochastic perturbations. The
equations are those of `ConvectionColumn` without a loss (`DraughtWind.column`). Layers and levels are numbered as
there.

* `momentum_column`: **the column keeps its momentum**, if there is no mass flux at its top and at the ground.
* `new_shift`: **a wind that is the same everywhere only adds to the result.** So the scheme changes nothing where the
  draughts have the wind of the air around them and this does not change with height (`new_uniform`).

Then `CUMASTRN` turns the kinetic energy that is lost into heat (`LMFUVDIS`, on by default).

* `sum_frictionHeat`: the heat that the layers receive together is `frictionTotal`, `ZSUM12 * ZRG` in the program.
* `energy_gain`: **this is more than the kinetic energy that the column has lost in the step**, if the wind changes,
  by half the time step squared times the squared rates of change of the wind. The reason is that the program
  multiplies the rate of change by the wind before the step, and not by the mean of the wind before and after it.

Here the wind before the step is that which the convection scheme reads, and the kinetic energy is that of this wind
and of the one that convection alone makes of it. How the program computes the wind in the draughts is not treated. In
one step there it makes each component of the wind in the updraught weaker by up to 0.3 m/s (`RUVPER`), which depends
on the observer. The arithmetic is exact.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K]

/-- What `CUDUDV` reads, for one component of the wind. -/
structure DraughtWind (K : Type*) where
  /-- Mass of a layer per area, `(PAPH(JK+1) - PAPH(JK)) / RG`. -/
  mass : ℕ → K
  /-- Upward mass flux of the updraught and, not positive, of the downdraught at a level, `PMFU` and `PMFD`. -/
  (up down : ℕ → K)
  /-- Wind in the draughts at a level, `PUU` and `PUD`. -/
  (windUp windDown : ℕ → K)
  /-- Wind in a layer before the step, `PUEN`. -/
  old : ℕ → K

namespace DraughtWind

variable (w : DraughtWind K) (dt : K)

/-- The equations that the program solves. -/
def column : ConvectionColumn K where
  mass := w.mass
  flux k := w.up k + w.down k
  carried k := w.up k * w.windUp k + w.down k * w.windDown k
  loss _ := 0
  old := w.old

/-- The wind after the step. -/
def new (k : ℕ) : K := w.column.new dt k

/-- The rate of change of the wind. -/
def tendency (k : ℕ) : K := (w.new dt k - w.old k) / dt

/-- The same flow with the wind `a` added everywhere. -/
def shift (a : K) : DraughtWind K where
  __ := w
  windUp k := w.windUp k + a
  windDown k := w.windDown k + a
  old k := w.old k + a

variable {w dt}

/-- **Convection moves momentum within the column and neither makes nor destroys it.** -/
theorem momentum_column {n : ℕ} (hm : ∀ k < n, w.mass k ≠ 0) (hd : ∀ k < n, w.column.diag dt k ≠ 0)
    (hu : w.up 0 = 0) (hw : w.down 0 = 0) (hun : w.up n = 0) (hwn : w.down n = 0) :
    ∑ k ∈ range n, w.mass k * (w.new dt k - w.old k) = 0 := by
  have := ConvectionColumn.column_new (c := w.column) hm hd (by simp [column, hu, hw]) (by simp [column, hun, hwn])
    (by simp [column, hun, hwn])
  have h0 : ∑ k ∈ range n, w.column.loss k = 0 := sum_eq_zero fun _ _ => rfl
  rwa [h0, mul_zero, neg_zero] at this

/-- **The result does not depend on how fast the observer moves.** -/
theorem new_shift (a : K) (hu : w.up 0 = 0) (hw : w.down 0 = 0) {k : ℕ} (hd : ∀ j ≤ k, w.column.diag dt j ≠ 0) :
    (w.shift a).new dt k = w.new dt k + a := by
  induction k with
  | zero =>
    have h := hd 0 le_rfl
    change _ / w.column.diag dt 0 = _ / w.column.diag dt 0 + a
    rw [div_add' _ _ _ h]
    congr 1
    simp only [ConvectionColumn.rhs, ConvectionColumn.diag, column, shift, hu, hw]
    ring
  | succ k ih =>
    have h := hd (k + 1) le_rfl
    have ih : (w.shift a).column.new dt k = w.column.new dt k + a := ih fun j hj => hd j (hj.trans k.le_succ)
    change (_ + _ * (w.shift a).column.new dt k) / w.column.diag dt (k + 1) = _ / w.column.diag dt (k + 1) + a
    rw [div_add' _ _ _ h, ih]
    congr 1
    simp only [ConvectionColumn.rhs, ConvectionColumn.diag, column, shift]
    ring

/-- **If the wind is the same everywhere, in the draughts too, convection does not change it.** -/
theorem new_uniform {a : K} (ho : ∀ k, w.old k = a) (hU : ∀ k, w.windUp k = a) (hD : ∀ k, w.windDown k = a)
    (hu : w.up 0 = 0) (hw : w.down 0 = 0) {k : ℕ} (hd : ∀ j ≤ k, w.column.diag dt j ≠ 0) : w.new dt k = a := by
  induction k with
  | zero =>
    change _ / w.column.diag dt 0 = a
    rw [div_eq_iff (hd 0 le_rfl)]
    simp only [ConvectionColumn.rhs, ConvectionColumn.diag, column, ho, hU, hD, hu, hw]
    ring
  | succ k ih =>
    have ih : w.column.new dt k = a := ih fun j hj => hd j (hj.trans k.le_succ)
    change (_ + _ * w.column.new dt k) / w.column.diag dt (k + 1) = a
    rw [div_eq_iff (hd _ le_rfl), ih]
    simp only [ConvectionColumn.rhs, ConvectionColumn.diag, column, ho, hU, hD]
    ring

end DraughtWind

/-! ### Heat from friction -/

/-- `ZSUM12 * ZRG`: the heat for the column per area and time. `u` and `v` are the wind before the step, and `du` and
`dv` its rates of change. -/
def frictionTotal (n : ℕ) (mass u v du dv : ℕ → K) : K := -∑ k ∈ range n, mass k * (u k * du k + v k * dv k)

/-- The heat that a layer receives per mass and time. The program divides the heat of the column according to the amount
`s` of the rate of change of the wind, `ZUV2`. -/
def frictionHeat (n : ℕ) (mass u v du dv s : ℕ → K) (k : ℕ) : K :=
  frictionTotal n mass u v du dv * s k / ∑ j ∈ range n, mass j * s j

/-- Kinetic energy of the column per area. -/
def kineticEnergy (n : ℕ) (mass u v : ℕ → K) : K := ∑ k ∈ range n, mass k * (u k ^ 2 + v k ^ 2) / 2

variable {n : ℕ} {mass u v du dv s : ℕ → K}

theorem sum_frictionHeat (h : ∑ k ∈ range n, mass k * s k ≠ 0) :
    ∑ k ∈ range n, mass k * frictionHeat n mass u v du dv s k = frictionTotal n mass u v du dv := by
  have (k : ℕ) : mass k * frictionHeat n mass u v du dv s k =
      frictionTotal n mass u v du dv / (∑ j ∈ range n, mass j * s j) * (mass k * s k) := by
    rw [frictionHeat]; ring
  simp_rw [this]
  rw [← mul_sum, div_mul_cancel₀ _ h]

variable [CharZero K]

/-- **Kinetic energy and heat together grow by this amount in the step.** -/
theorem energy_gain (dt : K) :
    kineticEnergy n mass (fun k => u k + dt * du k) (fun k => v k + dt * dv k) - kineticEnergy n mass u v +
      dt * frictionTotal n mass u v du dv = dt ^ 2 / 2 * ∑ k ∈ range n, mass k * (du k ^ 2 + dv k ^ 2) := by
  rw [kineticEnergy, kineticEnergy, frictionTotal, mul_neg, mul_sum, mul_sum, ← sum_sub_distrib, ← sub_eq_add_neg,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

end Bjerknes.Physics

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# Coupling the physics to the dynamics

The dynamics of OpenIFS gives new values of wind, temperature and water. The physics turns them into rates of change
(`GPMKTEND`), and one process after the other adds its own (`STATE_INCREMENT`). `STATE_UPDATE` computes the state that
the rates so far lead to (`arpifs/phys_ec/`, `arpifs/adiab/`, CY48R1.1).

* `stateUpdate_tendency`: going from new values to rates of change and back loses nothing.
* `stateUpdate_processes`: **neither does adding the processes one by one, whatever they do.**

In `processes` each process sees the state that the rates so far lead to. That is a simplification: convection and the
cloud scheme do so, but turbulence starts from the state before the step and treats the rates as a source, and the drag
of mountains sees only the state before the step. For the theorem this makes no difference, since it uses only the rate
that each process returns.

At the end, `SLTEND` averages the *slow* part of the rates along the trajectory: half is taken now at the arrival point,
and half from the step before at the departure point. Slow is everything that was added so far, except the dynamics,
turbulence with the drag of mountains, and the saturation adjustment of the cloud scheme. `SLTEND` saves it. At the
start of the next step `GPADDSLPHY` multiplies it by the time step, and the dynamics interpolates it to the departure
point; the wind is also turned to the directions at the arrival point.

* `averaged_eq`: after this the sum is the dynamics, the fast processes, and the weighted mean of the slow ones at the
  two ends of the trajectory.
* `slow_sum`: **over many steps in air at rest, the first step counts too much and the last too little**: with equal
  weights one and a half times and one half. All others count once. `slow_sum_const`: if the slow processes are
  constant, nothing is lost. A restart does not count as a first step.

**By default only wind, temperature, vapour, cloud fraction and ozone are averaged, not liquid, ice, rain and snow**
(`LPHY` in `sudefo_gflattr.F90`).

* `water_sum`: **so the total of water is not kept exactly, even in air at rest.** When slow processes turn vapour into
  rain, the rain counts at once and half of the loss of vapour one step later. Over many steps the error does not add
  up: it depends on the first and the last step only.

For moving air, `BjerknesTest/Coupling.lean` has an example where averaging changes the sum over the points. `SLTEND`
also removes supersaturation afterwards (`SupersaturationCheck`), and `QNEGAT` negative humidity (`HumidityBorrowing`).
Neither is included here. Everything is in exact arithmetic.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {K : Type*} [Field K]

section Sum

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- `GPMKTEND`: the rate of change that leads from `old` to `new` in the time `dt`. A state has any number of variables
and points. -/
def tendency (dt : K) (new old : V) : V := (1 / dt) • (new - old)

/-- `STATE_UPDATE`: the state `old` changed at the rate `a` for the time `dt`. -/
def stateUpdate (dt : K) (old a : V) : V := old + dt • a

/-- The sum of the rates after some processes, starting from that of the dynamics, `dyn`. `STATE_INCREMENT` adds the
rate of each process. Here each sees the state that the sum so far leads to. -/
def processes (dt : K) (old dyn : V) : List (V → V) → V
  | [] => dyn
  | f :: l => processes dt old (dyn + f (stateUpdate dt old dyn)) l

/-- The rates of the processes one by one. -/
def rates (dt : K) (old dyn : V) : List (V → V) → List V
  | [] => []
  | f :: l => f (stateUpdate dt old dyn) :: rates dt old (dyn + f (stateUpdate dt old dyn)) l

theorem stateUpdate_tendency {dt : K} (h : dt ≠ 0) (new old : V) : stateUpdate dt old (tendency dt new old) = new := by
  rw [stateUpdate, tendency, smul_smul, mul_one_div_cancel h, one_smul, add_sub_cancel]

/-- **Adding the processes one by one loses nothing.** -/
theorem stateUpdate_processes {dt : K} (h : dt ≠ 0) (new old : V) (l : List (V → V)) :
    stateUpdate dt old (processes dt old (tendency dt new old) l)
      = new + dt • (rates dt old (tendency dt new old) l).sum := by
  have : ∀ (l : List (V → V)) (a : V), processes dt old a l = a + (rates dt old a l).sum := fun l => by
    induction l with
    | nil => exact fun a => (add_zero a).symm
    | cons f l ih => exact fun a => by rw [processes, ih, rates, List.sum_cons, add_assoc]
  rw [this, stateUpdate, smul_add, ← add_assoc]
  exact congrArg (· + _) (stateUpdate_tendency h new old)

end Sum

/-- `PSAVTEND` in `SLTEND`: the slow part of the sum `all`. -/
def slowPart (all fast dyn : K) : K := all - fast - dyn

/-- `GPADDSLPHY`: the slow part that was saved, times the time step. In the first step there is none. The program adds
this to an array that is zero. -/
def saveSlow (dt slow : K) (firstStep : Bool) : K := if firstStep then 0 else slow * dt

/-- `PTENU` and the like in `SLTEND`: what is added to the sum. `w` is `RSLWX`, by default 1/2, and `departure` what
`GPADDSLPHY` gives, at the departure point. In the first step the slow part is not subtracted. -/
def averaging (w dt slow departure : K) (firstStep : Bool) : K :=
  (1 - w) * (-(if firstStep then 0 else 1) * slow + 1 / dt * departure)

/-- **The sum after `SLTEND`**, where `before` is the slow part of the step before at the departure point.
Interpolation is linear, so it does not matter that the time step is multiplied before it. -/
theorem averaged_eq {dt : K} (h : dt ≠ 0) (w all fast dyn before : K) :
    all + averaging w dt (slowPart all fast dyn) (saveSlow dt before false) false
      = dyn + fast + (w * slowPart all fast dyn + (1 - w) * before) := by
  simp only [averaging, saveSlow, slowPart, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- What the slow processes contribute to step `n` in air at rest, if `s n` is their rate computed in that step. -/
def slowUsed (w dt : K) (s : ℕ → K) (n : ℕ) : K :=
  s n + averaging w dt (s n) (saveSlow dt (s (n - 1)) (n == 0)) (n == 0)

/-- In the first step nothing has been saved, and the sum stays as it is. -/
theorem slowUsed_zero (w dt : K) (s : ℕ → K) : slowUsed w dt s 0 = s 0 := by
  simp [slowUsed, averaging, saveSlow]

theorem slowUsed_succ {dt : K} (h : dt ≠ 0) (w : K) (s : ℕ → K) (n : ℕ) :
    slowUsed w dt s (n + 1) = w * s (n + 1) + (1 - w) * s n := by
  have := averaged_eq h w (s (n + 1)) 0 0 (s n)
  simpa [slowUsed, slowPart] using this

/-- **The first step counts too much and the last too little.** -/
theorem slow_sum {dt : K} (h : dt ≠ 0) (w : K) (s : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (n + 1), slowUsed w dt s i = ∑ i ∈ range (n + 1), s i + (1 - w) * (s 0 - s n) := by
  induction n with
  | zero => simp [slowUsed_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1), slowUsed_succ h]
    ring

theorem slow_sum_const {dt : K} (h : dt ≠ 0) (w c : K) (n : ℕ) :
    ∑ i ∈ range (n + 1), slowUsed w dt (fun _ => c) i = (n + 1) * c := by
  simp [slow_sum h]

/-- **The total of water in air at rest**, if slow processes change vapour at the rates `v` and condensed water at the
rates `c`, and only vapour is averaged. Where they only turn one into the other, `v + c` is zero, and what remains on
the right is the error. -/
theorem water_sum {dt : K} (h : dt ≠ 0) (w : K) (v c : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (n + 1), (slowUsed w dt v i + c i)
      = ∑ i ∈ range (n + 1), (v i + c i) + (1 - w) * (v 0 - v n) := by
  rw [sum_add_distrib, slow_sum h, sum_add_distrib]
  ring

end Bjerknes.Physics

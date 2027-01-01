module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The limiter of the cloud scheme

The cloud scheme of OpenIFS moves water between five kinds: cloud liquid, cloud ice, rain, snow and vapour. Fast
processes are implicit. The others, such as melting and evaporation, are amounts that one kind gives to another during
the step, computed one by one. Together they can take more of a kind than there is. `CLOUDSC`
(`arpifs/phys_ec/cloudsc.F90`, 5.2.1, CY48R1.1) therefore reduces them first. It sorts the kinds by the part of their
losses that they can afford. Then it takes them in this order, computes that part again, and multiplies all losses of
the kind by it, together with the gains of the others that they pay for.

* `limitInOrder_total`: **this neither creates nor destroys water.**
* `limitInOrder_eq`, `parts_mem`: the losses of each kind are multiplied by one number between 0 and 1.
* `limitInOrder_ge`: no kind falls below zero by more than `ε` if some kind `v` can afford all its losses, and every
  chain in which one kind feeds a second and the second a third contains `v`.
* `cloudLimiter_ge`: **so the limiter does its job with the default settings, if the losses of vapour are not more than
  the vapour there is.** `coldPaths` and `warmPaths` list the exchanges that the program then computes. We read them
  from the code by hand; no program checks the lists.

**In general it does not.** When a kind is reduced, those it feeds may have to be reduced more than expected. If such a
kind feeds another one that was dealt with before, that one has lost a gain that it was counting on.
`BjerknesTest/CloudLimiter.lean` has an example with four kinds.

These are statements about exact arithmetic and about the amounts before the implicit part. That vapour can afford its
losses is not proved, nor that it is not negative at the start, which `CLOUDSC` does not check. By default vapour has
two losses. Deposition on snow is limited to what is above saturation. Condensation where the net mass flux of convection is
downward has no limit in `CLOUDSC` itself. But the convection scheme (`cuflxn.F90`) keeps the downdraught below 98 % of
the updraught, so this flux is not downward, except perhaps at the top of a downdraught, which `cumastrn.F90` changes
afterwards.

The program has 1e-14 for `ε` (`ZEPSEC`). After the implicit part it sets what is left below `ε` to zero and gives it to
vapour.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset Function

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [LinearOrder K]

/-- `ZRATIO`: the part of its losses that kind `j` can afford, for amounts `q` and gains `A`. Here `A j k` is what `j`
gains from `k`, negative if it loses, and `A j j` is what it gains from elsewhere. -/
def affordable (ε : K) (q : ι → K) (A : ι → ι → K) (j : ι) : K :=
  max (q j) ε / max (-∑ k, A j k) (max (q j) ε)

/-- The gains `A` if kind `j` may lose only the part `f j` of what it should. -/
def withParts (A : ι → ι → K) (f : ι → K) (a b : ι) : K :=
  A a b * (if A a b < 0 then f a else 1) * if A b a < 0 then f b else 1

section Defs

variable [DecidableEq ι]

/-- The work on kind `j`: all its losses, and the gains of others that they pay for, are multiplied by
`affordable`. -/
def limitLosses (ε : K) (q : ι → K) (A : ι → ι → K) (j a b : ι) : K :=
  A a b * (if a = j ∧ A j b < 0 then affordable ε q A j else 1) * if b = j ∧ A j a < 0 then affordable ε q A j else 1

/-- The limiter, for the kinds of water in a given order. -/
def limitInOrder (ε : K) (q : ι → K) (A : ι → ι → K) (order : List ι) : ι → ι → K := order.foldl (limitLosses ε q) A

/-- One step of the limiter, in terms of the parts. -/
def nextParts (ε : K) (q : ι → K) (A : ι → ι → K) (f : ι → K) (j : ι) : ι → K :=
  update f j (f j * affordable ε q (withParts A f) j)

/-- The parts at the end. -/
def parts (ε : K) (q : ι → K) (A : ι → ι → K) (order : List ι) : ι → K := order.foldl (nextParts ε q A) 1

end Defs

variable {ε : K} {q : ι → K} {A : ι → ι → K}

theorem affordable_eq_one (hε : 0 < ε) {j : ι} (h : -∑ k, A j k ≤ max (q j) ε) : affordable ε q A j = 1 := by
  rw [affordable, max_eq_right h, div_self (lt_max_of_lt_right hε).ne']

variable [IsStrictOrderedRing K]

theorem affordable_pos (hε : 0 < ε) (j : ι) : 0 < affordable ε q A j :=
  div_pos (lt_max_of_lt_right hε) (lt_max_of_lt_right (lt_max_of_lt_right hε))

theorem affordable_le_one (hε : 0 < ε) (j : ι) : affordable ε q A j ≤ 1 :=
  div_le_one_of_le₀ (le_max_right _ _) (lt_max_of_lt_right (lt_max_of_lt_right hε)).le

theorem affordable_mul_le (hε : 0 < ε) (j : ι) : affordable ε q A j * -∑ k, A j k ≤ max (q j) ε := by
  have h : 0 < max (-∑ k, A j k) (max (q j) ε) := lt_max_of_lt_right (lt_max_of_lt_right hε)
  rw [affordable, div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (lt_max_of_lt_right hε).le

theorem affordable_anti (hε : 0 < ε) {B : ι → ι → K} {j : ι} (h : ∑ k, A j k ≤ ∑ k, B j k) :
    affordable ε q A j ≤ affordable ε q B j :=
  div_le_div_of_nonneg_left (lt_max_of_lt_right hε).le (lt_max_of_lt_right (lt_max_of_lt_right hε))
    (max_le_max_right _ (neg_le_neg h))

omit [Fintype ι] in
theorem withParts_neg {f : ι → K} (hf : ∀ i, 0 < f i) (a b : ι) : withParts A f a b < 0 ↔ A a b < 0 := by
  have h : 0 < (if A a b < 0 then f a else 1) := by split_ifs <;> simp [hf]
  have h' : 0 < (if A b a < 0 then f b else 1) := by split_ifs <;> simp [hf]
  rw [withParts, mul_assoc]
  exact ⟨fun g => by_contra fun n => g.not_ge (mul_nonneg (not_lt.1 n) (mul_pos h h').le),
    fun g => mul_neg_of_neg_of_pos g (mul_pos h h')⟩

omit [Fintype ι] [IsStrictOrderedRing K] in
theorem withParts_symm {f : ι → K} (anti : ∀ a b, a ≠ b → A a b = -A b a) {a b : ι} (h : a ≠ b) :
    withParts A f a b = -withParts A f b a := by
  rw [withParts, withParts, anti a b h]
  ring

omit [Fintype ι] in
/-- Losses only get smaller. -/
theorem neg_withParts_le {f : ι → K} (hf : ∀ i, 0 < f i ∧ f i ≤ 1) (a b : ι) :
    -withParts A f a b ≤ max (-A a b) 0 := by
  have h : 0 ≤ (if A a b < 0 then f a else 1) ∧ (if A a b < 0 then f a else 1) ≤ 1 := by
    split_ifs <;> simp [(hf a).1.le, hf a]
  have h' : 0 ≤ (if A b a < 0 then f b else 1) ∧ (if A b a < 0 then f b else 1) ≤ 1 := by
    split_ifs <;> simp [(hf b).1.le, hf b]
  rw [withParts, mul_assoc]
  have m := mul_nonneg h.1 h'.1
  have m' := (mul_le_of_le_one_left h'.1 h.2).trans h'.2
  generalize (if A a b < 0 then f a else 1) * (if A b a < 0 then f b else 1) = c at m m' ⊢
  rcases le_total 0 (A a b) with n | n
  · exact le_max_of_le_right (by nlinarith [mul_nonneg n m])
  · exact le_max_of_le_left (by nlinarith)

section Order

variable [DecidableEq ι]

theorem limitLosses_withParts {f : ι → K} (hf : ∀ i, 0 < f i) (j : ι) :
    limitLosses ε q (withParts A f) j = withParts A (nextParts ε q A f j) := by
  funext a b
  simp only [limitLosses, withParts_neg hf, nextParts]
  generalize affordable ε q (withParts A f) j = r
  rw [withParts, withParts]
  have u : ∀ i, update f j (f j * r) i = f i * if i = j then r else 1 := fun i => by
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  rw [u, u]
  rcases eq_or_ne a j with ha | ha <;> rcases eq_or_ne b j with hb | hb <;>
    simp only [ha, hb, true_and, false_and, ite_true, ite_false, mul_one] <;> split_ifs <;> ring

theorem nextParts_mem (hε : 0 < ε) {f : ι → K} (hf : ∀ i, 0 < f i ∧ f i ≤ 1) (j i : ι) :
    0 < nextParts ε q A f j i ∧ nextParts ε q A f j i ≤ 1 := by
  unfold nextParts
  by_cases h : i = j
  · subst h
    rw [update_self]
    exact ⟨mul_pos (hf i).1 (affordable_pos hε i),
      (mul_le_of_le_one_right (hf i).1.le (affordable_le_one hε i)).trans (hf i).2⟩
  · rw [update_of_ne h]
    exact hf i

theorem foldl_mem (hε : 0 < ε) (l : List ι) {f : ι → K} (hf : ∀ i, 0 < f i ∧ f i ≤ 1) :
    ∀ i, 0 < l.foldl (nextParts ε q A) f i ∧ l.foldl (nextParts ε q A) f i ≤ 1 := by
  induction l generalizing f with
  | nil => exact hf
  | cons j l ih => exact ih (nextParts_mem hε hf j)

theorem parts_mem (hε : 0 < ε) (l : List ι) (i : ι) : 0 < parts ε q A l i ∧ parts ε q A l i ≤ 1 :=
  foldl_mem hε l (fun _ => by simp) i

/-- **The limiter multiplies the losses of every kind by one number**, if exchanges are equal and opposite and sources
from outside are not negative. By `parts_mem` it lies between 0 and 1. -/
theorem limitInOrder_eq (hε : 0 < ε) (l : List ι) : limitInOrder ε q A l = withParts A (parts ε q A l) := by
  have : ∀ (l : List ι) (f : ι → K), (∀ i, 0 < f i ∧ f i ≤ 1) →
      l.foldl (limitLosses ε q) (withParts A f) = withParts A (l.foldl (nextParts ε q A) f) := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons j l ih =>
      intro f hf
      rw [List.foldl_cons, limitLosses_withParts (fun i => (hf i).1), ih _ (nextParts_mem hε hf j), List.foldl_cons]
  have h := this l 1 (fun _ => by simp)
  have o : withParts A 1 = A := by funext a b; simp [withParts]
  rwa [o] at h

omit [IsStrictOrderedRing K] in
theorem foldl_of_notMem {l : List ι} {i : ι} (h : i ∉ l) (f : ι → K) : l.foldl (nextParts ε q A) f i = f i := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2, nextParts, update_of_ne h.1]

/-- **The limiter neither creates nor destroys water.** -/
theorem limitInOrder_total (hε : 0 < ε) (anti : ∀ a b, a ≠ b → A a b = -A b a) (diag : ∀ a, 0 ≤ A a a) (l : List ι) :
    ∑ j, ∑ k, limitInOrder ε q A l j k = ∑ j, A j j := by
  rw [limitInOrder_eq hε]
  generalize parts ε q A l = f
  have s : ∑ j, ∑ k, (withParts A f j k - if k = j then A j j else 0) = 0 := by
    have : ∑ j, ∑ k, (withParts A f j k - if k = j then A j j else 0)
        = -∑ j, ∑ k, (withParts A f j k - if k = j then A j j else 0) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j k with rfl | h
      · simp [withParts, (diag j).not_gt]
      · rw [ite_eq_right h, ite_eq_right h.symm, sub_zero, sub_zero, withParts_symm anti h]
    linarith
  simpa [sum_sub_distrib, sub_eq_zero] using s

/-- **When the limiter works.** Let `v` be a kind of water whose losses together are not more than its amount, and let
every chain in which one kind feeds a second and the second a third contain `v`. Then no kind of water falls below zero
by more than `ε`, before the implicit part of the scheme. -/
theorem limitInOrder_ge (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j) (anti : ∀ a b, a ≠ b → A a b = -A b a)
    (diag : ∀ a, 0 ≤ A a a) {v : ι} (hv : ∑ k, max (-A v k) 0 ≤ q v)
    (chain : ∀ x y z, 0 < A y x → 0 < A z y → x ≠ y → y ≠ z → x = v ∨ y = v ∨ z = v) {l : List ι} (nd : l.Nodup)
    (all : ∀ j, j ∈ l) (sorted : l.Pairwise fun i j => affordable ε q A i ≤ affordable ε q A j) (j : ι) :
    -ε ≤ q j + ∑ k, limitInOrder ε q A l j k := by
  rw [limitInOrder_eq hε]
  have vs : ∀ f : ι → K, (∀ i, 0 < f i ∧ f i ≤ 1) → -∑ k, withParts A f v k ≤ q v := fun f hf => by
    rw [← sum_neg_distrib]
    exact (sum_le_sum fun k _ => neg_withParts_le hf v k).trans hv
  by_cases hj : j = v
  · subst hj
    linarith [vs _ (parts_mem (q := q) (A := A) hε l)]
  have v1 : ∀ (l : List ι) (f : ι → K), (∀ i, 0 < f i ∧ f i ≤ 1) → f v = 1 →
      l.foldl (nextParts ε q A) f v = 1 := fun l => by
    induction l with
    | nil => exact fun _ _ h => h
    | cons i l ih =>
      refine fun f hf h => ih _ (nextParts_mem hε hf i) ?_
      rw [nextParts]
      rcases eq_or_ne v i with rfl | n
      · rw [update_self, h, one_mul, affordable_eq_one hε ((vs f hf).trans (le_max_left _ _))]
      · rw [update_of_ne n, h]
  have v1 (l : List ι) : parts ε q A l v = 1 := v1 l 1 (fun _ => by simp) rfl
  -- the part at the end is the one found at the time
  have at_time : ∀ {P T : List ι} {i : ι}, l = P ++ i :: T →
      i ∉ P ∧ parts ε q A P i = 1 ∧ parts ε q A l i = affordable ε q (withParts A (parts ε q A P)) i := by
    rintro P T i rfl
    have n := List.nodup_middle.1 nd
    rw [List.nodup_cons, List.mem_append, not_or] at n
    have o : parts ε q A P i = 1 := foldl_of_notMem n.1.1 _
    refine ⟨n.1.1, o, ?_⟩
    rw [parts, List.foldl_append, List.foldl_cons, foldl_of_notMem n.1.2, nextParts, update_self]
    change parts ε q A P i * _ = _
    rw [o, one_mul]
    rfl
  obtain ⟨P, T, e⟩ := List.append_of_mem (all j)
  obtain ⟨hP, fj, rj⟩ := at_time e
  have hf := parts_mem (q := q) (A := A) hε P
  have hr := parts_mem (q := q) (A := A) hε l
  have same : ∀ k ∈ P, parts ε q A l k = parts ε q A P k := fun k hk => by
    have : k ∉ j :: T := fun h => by
      rw [e, List.nodup_append] at nd
      exact nd.2.2 k hk k h rfl
    rw [e, parts, List.foldl_append, foldl_of_notMem this]
    rfl
  have pos : ∀ {a b}, a ≠ b → 0 < A a b → A b a < 0 := fun h p => by linarith [anti _ _ h]
  have later : ∀ k ∉ P, k ≠ j → 0 < A j k → parts ε q A l j ≤ parts ε q A l k := fun k hk n h => by
    rcases eq_or_ne k v with rfl | kv
    · exact (hr j).2.trans_eq (v1 l).symm
    obtain ⟨P', T', e'⟩ := List.append_of_mem (all k)
    obtain ⟨-, fk, rk⟩ := at_time e'
    have s : ∀ x, withParts A (parts ε q A P') k x = A k x := fun x => by
      rcases eq_or_ne x k with rfl | nx
      · simp [withParts, (diag x).not_gt]
      rcases lt_trichotomy (A k x) 0 with g | g | g
      · have : 0 < A x k := by linarith [anti _ _ nx]
        simp [withParts, g, this.not_gt, fk]
      · simp [withParts, g]
      · rcases chain x k j g h nx n with rfl | rfl | rfl
        · simp [withParts, g.not_gt, v1]
        · exact absurd rfl kv
        · exact absurd rfl hj
    have kT : k ∈ T := by
      have := all k
      rw [e, List.mem_append, List.mem_cons] at this
      tauto
    rw [rk, show affordable ε q (withParts A (parts ε q A P')) k = affordable ε q A k by simp only [affordable, s], rj]
    refine (affordable_anti hε (sum_le_sum fun x _ => ?_)).trans ?_ (b := affordable ε q A j)
    · rcases lt_or_ge (A j x) 0 with g | g
      · have : ¬A x j < 0 := fun g' => by
          rcases eq_or_ne x j with rfl | nx
          · exact (diag x).not_gt g
          · linarith [anti _ _ nx]
        simp [withParts, g, this, fj]
      · rw [withParts, ite_eq_right g.not_gt, mul_one]
        split_ifs
        · exact mul_le_of_le_one_right g (hf x).2
        · rw [mul_one]
    · rw [e, List.pairwise_append, List.pairwise_cons] at sorted
      exact sorted.2.1.1 k kT
  have key : parts ε q A l j * ∑ k, withParts A (parts ε q A P) j k ≤ ∑ k, withParts A (parts ε q A l) j k := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rcases eq_or_ne k j with rfl | n
    · simpa [withParts, (diag k).not_gt] using mul_le_of_le_one_left (diag k) (hr k).2
    rcases lt_trichotomy (A j k) 0 with g | g | g
    · have : 0 < A k j := by linarith [anti _ _ n]
      simp [withParts, g, this.not_gt, fj, mul_comm]
    · simp [withParts, g]
    · have g' := pos n.symm g
      simp only [withParts, g.not_gt, g', ite_true, ite_false, mul_one]
      have : parts ε q A l j * parts ε q A P k ≤ parts ε q A l k := by
        by_cases hk : k ∈ P
        · rw [same k hk]
          exact mul_le_of_le_one_left (hf k).1.le (hr j).2
        · rw [show parts ε q A P k = 1 from foldl_of_notMem hk _, mul_one]
          exact later k hk n g
      nlinarith
  have b := affordable_mul_le (q := q) (A := withParts A (parts ε q A P)) hε j
  rw [← rj] at b
  have : max (q j) ε ≤ q j + ε := max_le (by linarith) (by linarith [hq j])
  linarith

end Order

/-- The kinds of water in the cloud scheme (`NCLDQL`, `NCLDQI`, `NCLDQR`, `NCLDQS`, `NCLDQV`). -/
inductive Water
  | liquid | ice | rain | snow | vapour
  deriving DecidableEq, Fintype

open Water in
/-- The exchanges, from and to, that the program computes explicitly with its default settings where the temperature is
at most 0 °C. -/
def coldPaths : List (Water × Water) :=
  [(liquid, vapour), (vapour, liquid), (ice, vapour), (vapour, ice), (liquid, ice), (rain, ice), (rain, snow),
    (rain, vapour), (snow, vapour), (vapour, snow)]

open Water in
/-- The same above 0 °C. -/
def warmPaths : List (Water × Water) :=
  [(liquid, vapour), (vapour, liquid), (ice, vapour), (vapour, ice), (ice, rain), (snow, rain), (rain, vapour),
    (snow, vapour)]

/-- **With the default settings the limiter leaves no kind of water below zero by more than `ε`**, as long as the losses
of vapour together are not more than its amount. -/
theorem cloudLimiter_ge {ε : K} {q : Water → K} {A : Water → Water → K} (hε : 0 < ε)
    (hq : ∀ j, 0 ≤ q j) (anti : ∀ a b, a ≠ b → A a b = -A b a) (diag : ∀ a, 0 ≤ A a a)
    (vapour : ∑ k, max (-A .vapour k) 0 ≤ q .vapour) {paths : List (Water × Water)}
    (default : paths = coldPaths ∨ paths = warmPaths) (only : ∀ a b, a ≠ b → 0 < A b a → (a, b) ∈ paths)
    {l : List Water} (nd : l.Nodup) (all : ∀ j, j ∈ l)
    (sorted : l.Pairwise fun i j => affordable ε q A i ≤ affordable ε q A j) (j : Water) :
    -ε ≤ q j + ∑ k, limitInOrder ε q A l j k := by
  refine limitInOrder_ge hε hq anti diag vapour (fun x y z h h' n n' => ?_) nd all sorted j
  have c : ∀ paths, paths = coldPaths ∨ paths = warmPaths → ∀ x y z : Water, (x, y) ∈ paths → (y, z) ∈ paths →
      x = .vapour ∨ y = .vapour ∨ z = .vapour := by
    rintro _ (rfl | rfl) <;> decide
  exact c _ default x y z (only x y n h) (only y z n' h')

end Bjerknes.Physics

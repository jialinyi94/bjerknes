module

public import Bjerknes.Physics.CloudLimiter
public import Bjerknes.Physics.CloudSolver

/-!
# Water and heat of a column in the cloud scheme

`CLOUDSC` works through a column from the top down (`arpifs/phys_ec/cloudsc.F90`, CY48R1.1). In each layer it limits
the explicit exchanges (`CloudLimiter`), solves for the new amounts and removes small ones (`CloudSolver`). What falls
out of a layer and what sinks with the air around convective updraughts enters the next layer. Both are computed from
the new amounts after the removal (`ZPFPLSX` in 5.3, `ZLCUST` in 3.3). We read from the code that the next layer
receives exactly what the one above has lost; here this is part of the definition (`fromAbove`, `Computed.diag`).

* `column_water`: **the water of the column changes by what the scheme takes from convection and what leaves at the
  ground, and by the gaps that the removal of small amounts leaves in each layer** (`resetSmall_budget`).
* `column_gap_le`: if the right-hand side of each solve has at most `δ` below zero in total, and `δ` is at least the
  threshold `ε`, the gaps are at most `δ` times the sum of what the rates of leaving would carry of a whole layer.
* `column_heat`: **temperature minus the latent heat of the condensed water has no such gap.** It changes only by what
  the water that enters and leaves carries, because the program computes the warming from the new amounts after the
  removal (`ZFLUXQ` in 6.1). The program's own check of the heat (`ZSUMH1` in 8) uses the same quantity. But where water
  is lost, the air is cooled as if it had evaporated. So temperature plus the latent heat of vapour does have the gap,
  times the latent heat; `BjerknesTest/CloudColumn.lean` has an example.

The column starts at level `NCLDTOP`; above it the scheme moves no water. The lowest layer has no convective sink, so
what leaves there is precipitation. Not included: the cleaning of the input in section 2, which evaporates negative and
small amounts, and all cloud water where there is hardly any cloud; and the check for supersaturation at the end
(`check_water`), with the removal of what it leaves below zero. The statements are about exact arithmetic and one step.
They do not say that the rates are right.
-/

@[expose] public section

namespace Bjerknes.Physics

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [LinearOrder K]

/-- One layer in one step of the cloud scheme. Amounts are per kg of air. -/
structure CloudLayer (ι K : Type*) where
  /-- The mass of air per area. -/
  mass : K
  /-- The amounts before, `ZQX` after the cleaning in section 2. -/
  q : ι → K
  /-- What the scheme takes from convection, `PLUDELI` and `PSNDE`. It takes no liquid and ice where the updraught has
  less than 1e-14 of them, and nothing in the lowest layer. -/
  inflow : ι → K
  /-- The explicit exchanges, `ZSOLQA`. -/
  A : ι → ι → K
  /-- The order in which the limiter takes the kinds of water. -/
  order : List ι
  /-- The rates of falling out, `ZFALLSINK`. -/
  fall : ι → K
  /-- The implicit rates, `ZSOLQB`. On the diagonal is the convective sink. -/
  B : ι → ι → K
  /-- The solution, `ZQXN` before the removal of small amounts. -/
  x : ι → K

namespace CloudLayer

variable (ε : K) (v : ι) (c : CloudLayer ι K)

/-- The amounts at the end. -/
def final : ι → K := resetSmall ε v c.x

/-- What goes to the layer below, per area. -/
def out (j : ι) : K := c.mass * ((c.fall j + c.B j j) * c.final ε v j)

/-- What the removal of small amounts leaves out of the budget, per area. -/
def gap : K := c.mass * ∑ j with j ≠ v ∧ c.x j < ε, (c.fall j + c.B j j) * c.x j

/-- The change of temperature in 6.1, from the water that condensed here. `L` is the latent heat divided by the heat
capacity, `RALVDCP` or `RALSDCP`. -/
def warming (L above : ι → K) : K :=
  ∑ j with j ≠ v, L j * (c.final ε v j - c.q j - (c.inflow j + above j / c.mass - (c.fall j + c.B j j) * c.final ε v j))

/-- The layer is computed as in the program, with `above` coming from the layer above, per area. -/
structure Computed (above : ι → K) : Prop where
  mass_pos : 0 < c.mass
  /-- What one kind gains from another, the other loses. -/
  anti : ∀ a b, a ≠ b → c.A a b = -c.A b a
  diag : ∀ j, c.A j j = c.inflow j + above j / c.mass
  inflow_nonneg : ∀ j, 0 ≤ c.inflow j
  fall_nonneg : ∀ j, 0 ≤ c.fall j
  B_nonneg : ∀ i j, 0 ≤ c.B i j
  solves : ∀ j, ∑ k, cloudMatrix c.fall c.B j k * c.x k = c.q j + ∑ k, limitInOrder ε c.q c.A c.order j k
  /-- Vapour does not leave the layer. -/
  vapour : c.fall v + c.B v v = 0

end CloudLayer

/-- What enters layer `k` from above, per area. -/
def fromAbove (ε : K) (v : ι) (c : ℕ → CloudLayer ι K) : ℕ → ι → K
  | 0 => 0
  | k + 1 => (c k).out ε v

variable {ε : K} {v : ι}

section Ordered

variable [IsStrictOrderedRing K]

/-- After the removal no kind but vapour is below zero, and vapour does not leave. -/
theorem CloudLayer.Computed.out_nonneg {c : CloudLayer ι K} {above : ι → K} (hε : 0 < ε) (h : c.Computed ε v above)
    (j : ι) : 0 ≤ c.out ε v j := by
  rcases eq_or_ne j v with rfl | n
  · simp [CloudLayer.out, h.vapour]
  refine mul_nonneg h.mass_pos.le (mul_nonneg (add_nonneg (h.fall_nonneg j) (h.B_nonneg j j)) ?_)
  simp only [CloudLayer.final, resetSmall, n, ite_false]
  split_ifs with g
  · exact le_rfl
  · exact hε.le.trans (not_lt.1 g)

theorem CloudLayer.Computed.water {c : CloudLayer ι K} {above : ι → K} (hε : 0 < ε) (ha : ∀ j, 0 ≤ above j)
    (h : c.Computed ε v above) :
    c.mass * ∑ j, c.final ε v j + ∑ j, c.out ε v j
      = c.mass * ∑ j, (c.q j + c.inflow j) + ∑ j, above j - c.gap ε v := by
  have b := resetSmall_budget h.vapour ε h.solves
  have d : ∀ j, 0 ≤ c.A j j := fun j => by
    rw [h.diag]
    exact add_nonneg (h.inflow_nonneg j) (div_nonneg (ha j) h.mass_pos.le)
  have t := limitInOrder_total (q := c.q) hε h.anti d c.order
  have m := h.mass_pos.ne'
  simp only [CloudLayer.out, CloudLayer.gap, CloudLayer.final, ← mul_sum, ← mul_add, b]
  rw [sum_add_distrib, t, mul_sub]
  simp only [h.diag, sum_add_distrib, ← sum_div]
  field_simp
  ring

/-- **The water of a column.** -/
theorem column_water {c : ℕ → CloudLayer ι K} (hε : 0 < ε) (n : ℕ)
    (h : ∀ k < n, (c k).Computed ε v (fromAbove ε v c k)) :
    ∑ k ∈ range n, (c k).mass * ∑ j, (c k).final ε v j + ∑ j, fromAbove ε v c n j
      = ∑ k ∈ range n, (c k).mass * ∑ j, ((c k).q j + (c k).inflow j) - ∑ k ∈ range n, (c k).gap ε v := by
  induction n with
  | zero => simp [fromAbove]
  | succ n ih =>
    have a := ih fun k hk => h k (hk.trans n.lt_succ_self)
    have up : ∀ j, 0 ≤ fromAbove ε v c n j := by
      cases n with
      | zero => exact fun _ => le_rfl
      | succ m => exact (h m (by omega)).out_nonneg hε
    have b := (h n n.lt_succ_self).water hε up
    simp only [sum_range_succ, fromAbove]
    linarith

/-- **The gaps are small**, if in every layer the right-hand side has at most `δ` below zero in total, and `ε ≤ δ`. -/
theorem column_gap_le {c : ℕ → CloudLayer ι K} {δ : K} (n : ℕ)
    (h : ∀ k < n, (c k).Computed ε v (fromAbove ε v c k)) (hε : ε ≤ δ)
    (hy : ∀ k < n, ∑ j, max (-((c k).q j + ∑ i, limitInOrder ε (c k).q (c k).A (c k).order j i)) 0 ≤ δ) :
    |∑ k ∈ range n, (c k).gap ε v| ≤ δ * ∑ k ∈ range n, (c k).mass * ∑ j, ((c k).fall j + (c k).B j j) := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk := mem_range.1 hk
  have g := h k hk
  have m := g.mass_pos
  rw [CloudLayer.gap, abs_mul, abs_of_pos m, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (resetSmall_gap_le g.fall_nonneg g.B_nonneg g.solves (hy k hk) hε) m.le

end Ordered

/-- **The heat of a column**, divided by the heat capacity. On the left is the change of temperature minus that of the
latent heat of the condensed water. On the right is what leaves at the ground and what comes from
convection. This follows from how `warming` is written; it does not need `Computed`. -/
theorem column_heat {c : ℕ → CloudLayer ι K} (L : ι → K) (n : ℕ) (hm : ∀ k < n, (c k).mass ≠ 0) :
    ∑ k ∈ range n, (c k).mass * ((c k).warming ε v L (fromAbove ε v c k)
        - ∑ j with j ≠ v, L j * ((c k).final ε v j - (c k).q j))
      = ∑ j with j ≠ v, L j * fromAbove ε v c n j
        - ∑ k ∈ range n, (c k).mass * ∑ j with j ≠ v, L j * (c k).inflow j := by
  induction n with
  | zero => simp [fromAbove]
  | succ n ih =>
    rw [sum_range_succ, ih fun k hk => hm k (hk.trans n.lt_succ_self), sum_range_succ]
    have m := hm n n.lt_succ_self
    have : (c n).mass * ((c n).warming ε v L (fromAbove ε v c n)
        - ∑ j with j ≠ v, L j * ((c n).final ε v j - (c n).q j))
        = ∑ j with j ≠ v, L j * fromAbove ε v c (n + 1) j - ∑ j with j ≠ v, L j * fromAbove ε v c n j
          - (c n).mass * ∑ j with j ≠ v, L j * (c n).inflow j := by
      simp only [CloudLayer.warming, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [fromAbove, CloudLayer.out]
      field_simp
      ring
    rw [this]
    ring

end Bjerknes.Physics

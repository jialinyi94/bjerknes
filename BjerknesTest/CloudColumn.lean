module

import Bjerknes.Physics.CloudColumn

/-!
Two layers of 1 kg/m² with rain, `0`, and vapour, `1`. Half of the rain in the upper one comes from convection, and
half of it leaves, by falling and by sinking. In the lower one nearly all of it falls out, and the little that stays
is given to vapour. So the ground receives nothing: the rain that the solve has sent there is lost. The example is
made up, with a threshold of 1/100 in place of 1e-14, to show that the gap in `column_water` is real.
-/

open Bjerknes.Physics

namespace BjerknesTest.CloudColumn

def upper : CloudLayer (Fin 2) ℚ where
  mass := 1
  q := ![1 / 2, 1]
  inflow := ![1 / 2, 0]
  A := ![![1 / 2, 0], 0]
  order := [0, 1]
  fall := ![1 / 2, 0]
  B := ![![1 / 2, 0], 0]
  x := ![1 / 2, 1]

def lower : CloudLayer (Fin 2) ℚ where
  mass := 1
  q := ![0, 1]
  inflow := 0
  A := ![![1 / 2, 0], 0]
  order := [0, 1]
  fall := ![99, 0]
  B := 0
  x := ![1 / 200, 1]

def column (k : ℕ) : CloudLayer (Fin 2) ℚ := if k = 0 then upper else lower

theorem computed : ∀ k < 2, (column k).Computed (1 / 100) 1 (fromAbove (1 / 100) 1 column k) := by
  have out : (column 0).out (1 / 100) 1 = ![1 / 2, 0] := by decide +kernel
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · constructor <;> decide +kernel
  · simp only [fromAbove, out]
    constructor <;> decide +kernel

example := column_water (by norm_num) 2 computed
example := column_gap_le (δ := 1 / 100) 2 computed le_rfl (by decide +kernel)
example := column_heat (ε := 1 / 100) (v := 1) (c := column) ![1, 0] 2 fun k hk => (computed k hk).mass_pos.ne'

/-- There are 5/2 kg/m² before the step, 1/2 comes from convection, and 2 + 101/200 are there after it. Nothing reaches
the ground. -/
example : fromAbove (1 / 100) 1 column 2 = 0 := by decide +kernel
example : ∑ k ∈ Finset.range 2, ∑ j, ((column k).q j + (column k).inflow j) = 3 := by decide +kernel
example : ∑ k ∈ Finset.range 2, ∑ j, (column k).final (1 / 100) 1 j = 2 + 101 / 200 := by decide +kernel
example : ∑ k ∈ Finset.range 2, (column k).gap (1 / 100) 1 = 99 / 200 := by decide +kernel

/-- Temperature plus the latent heat of vapour, with a latent heat of 1, falls by the same 99/200. -/
example : ∑ k ∈ Finset.range 2, ((column k).warming (1 / 100) 1 1 (fromAbove (1 / 100) 1 column k)
    + ((column k).final (1 / 100) 1 1 - (column k).q 1)) = -(99 / 200) := by decide +kernel

end BjerknesTest.CloudColumn

module

import Bjerknes.Column.Enclosure

/-!
# Example: bounds for a two-layer column with zero pressure at the top
-/

open Bjerknes.Column Bjerknes.Column.Input Bjerknes.Numeric

namespace BjerknesTest.Enclosure

def column : Input where
  n := 2
  toppres := 1 / 10
  alphaTop := 1
  R := 287
  phis := 0
  ps := 100000
  A := fun k => if k = 1 then 20000 else 0
  B := fun k => if k = 2 then 1 else 0
  T := fun _ => 250

/-- The hypotheses of `enclosures_spec` hold. -/
theorem valid : column.Valid := by decide +kernel

/-- The geopotential of the lower layer lies between 42880 and 42881 J/kg. -/
example :
    let φ := layerGeopotential column.n column.R column.phis (fun i => column.T i)
      (delta column.toppres column.pReal) (alpha column.toppres column.alphaTop column.pReal) 1
    (42880 : ℝ) < φ ∧ φ < 42881 := by
  intro φ
  have h := ((enclosures_spec valid 64 21).1 1 (by decide)).2.2.2
  -- Remove the lookup tables, which the kernel cannot evaluate.
  simp only [enclosures, lookup_table] at h
  refine ⟨lt_of_lt_of_le ?_ h.1, lt_of_le_of_lt h.2 ?_⟩
  · exact_mod_cast (by decide +kernel : (42880 : ℚ) < Bounds.lo _)
  · exact_mod_cast (by decide +kernel : Bounds.hi _ < (42881 : ℚ))

end BjerknesTest.Enclosure

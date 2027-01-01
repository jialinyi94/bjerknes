module

import Bjerknes.Column.PressureOrder

/-!
# Example: two layers of 500 hPa have ordered level pressures
-/

open Bjerknes.Column

namespace BjerknesTest.PressureOrder

/-- All hypotheses are met, and both conditions hold for equal layers. -/
example : 0 < twoLevelPressure (fun _ => 50000) 0 ∧
    twoLevelPressure (fun _ => 50000) 0 < twoLevelPressure (fun _ => 50000) 1 ∧
    twoLevelPressure (fun _ => 50000) 1 < twoLevelPressure (fun _ => 50000) 2 :=
  ⟨twoLevel_pressure_pos_iff.2 (by norm_num), twoLevel_pressure_lt (by norm_num) (by norm_num),
    twoLevel_pressure_lt_surface_iff.2 (by norm_num)⟩

end BjerknesTest.PressureOrder

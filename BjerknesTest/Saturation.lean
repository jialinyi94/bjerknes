module

import Bjerknes.Physics.Saturation

/-!
# Examples for saturation humidity
-/

open Bjerknes.Physics

namespace BjerknesTest.Saturation

/-- At 0 °C both formulas give `R2ES`. -/
example : overLiquid 273.16 = 1 ∧ overIce 273.16 = 1 := by simp [overLiquid, overIce, growth]

/-- Halfway between -23 °C and 0 °C a quarter of the cloud is liquid. -/
example : liquidPart 23 261.66 = 1 / 4 := by norm_num [liquidPart]

/-- Where the vapour pressure is a tenth of the pressure, with a ratio of 5/8 between the gas constants, humidity is
5/77. -/
example : saturationHumidity (3 / 5) 1 (1 / 16) = 5 / 77 := by norm_num [saturationHumidity, humidity]

/-- The cap: however high the vapour pressure, humidity stays at 5/7. -/
example : saturationHumidity (3 / 5) 1 100 = 5 / 7 := by norm_num [saturationHumidity, humidity]

/-- The hypotheses hold for ordinary values: 380 Pa for `R2ES`, 50 kPa and the temperatures 250 K and 280 K. -/
example : satur 23 0.608 380 50000 250 ≤ satur 23 0.608 380 50000 280 :=
  satur_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BjerknesTest.Saturation

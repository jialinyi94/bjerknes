module

public import Bjerknes.Numeric.FixedPoint

/-!
# Formulas of the cloud scheme with 200 binary digits after the point

The definitions in `Bjerknes/Physics/Saturation.lean` and `SupersaturationCheck.lean` contain the exponential function,
so they cannot be evaluated without rounding. This file repeats their formulas under the same names. Nothing proves that
it does so correctly. The comparisons with the Fortran in `cloud/` and `coupling/` use it.
-/

@[expose] public section

namespace Bjerknes.Numeric

/-- A decimal number. -/
def dec (x : ℚ) : Fix := .ofRat x

instance : LE Fix := ⟨fun x y => x.raw ≤ y.raw⟩
instance : LT Fix := ⟨fun x y => x.raw < y.raw⟩
instance (x y : Fix) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.raw ≤ y.raw))
instance (x y : Fix) : Decidable (x < y) := inferInstanceAs (Decidable (x.raw < y.raw))
def least (x y : Fix) : Fix := if x ≤ y then x else y
def most (x y : Fix) : Fix := if x ≤ y then y else x

/-! ### `Saturation.lean` -/

def zero : Fix := dec 273.16
def growth (c b T : Fix) : Fix := .exp (c * (T - zero) / (T - b))
def overLiquid (T : Fix) : Fix := growth (dec 17.502) (dec 32.19) T
def overIce (T : Fix) : Fix := growth (dec 22.587) (dec (-0.7)) T
def liquidPart (w T : Fix) : Fix :=
  let x := (most (zero - w) (least zero T) - (zero - w)) / w
  least 1 (x * x)
def overMixed (w T : Fix) : Fix := liquidPart w T * overLiquid T + (1 - liquidPart w T) * overIce T
def humidity (r x : Fix) : Fix := x / (1 - r * x)
def satur (w r e₀ p T : Fix) : Fix := humidity r (least (dec (1 / 2)) (e₀ * overMixed w T / p))

/-! ### `SupersaturationCheck.lean` -/

structure Layer where
  (r e₀ p Lv Ls s : Fix)

/-- The results of the check: changes of temperature, vapour, cloudy area, liquid and ice. -/
def supersaturationCheck (c : Layer) (ε q a T : Fix) (warmAll : Bool) : Array Fix := Id.run do
  let half := dec (1 / 2)
  let T := most T 160
  let a := most (least a 1) 0
  let l := liquidPart 23 T
  let x := least half (c.e₀ * overMixed 23 T / c.p)
  let inCloud := humidity c.r x
  let overPure := if zero < T then overLiquid T else overIce T
  let koop := least (least half (c.e₀ * overPure / c.p) * (dec 2.583 - dec 0.0048116 * T))
    (least half (c.e₀ * overLiquid T / c.p))
  let inClear := (humidity c.r koop + inCloud) / 2
  let bound (a : Fix) := a * inCloud + (1 - a) * inClear
  let (u, v) := (T - dec 32.19, T - dec (-0.7))
  let correction := 1 + inCloud / (1 - c.r * x) * (l * (dec 17.502 * (zero - dec 32.19) * c.Lv / (u * u))
    + (1 - l) * (dec 22.587 * (zero - dec (-0.7)) * c.Ls / (v * v)))
  let excess := most (q - bound a) 0
  let newCloud := if ε < excess then (1 - a) * (l + (1 - l) * c.s) else 0
  let condensed := if ε < excess then (q - bound (a + newCloud)) / correction else excess
  let addHeat := (l * c.Lv + (1 - l) * c.Ls) * condensed
  let part := if warmAll then if dec 235.16 ≤ T + addHeat then 1 else 0 else l
  return #[addHeat, -condensed, newCloud, condensed * part, condensed * (1 - part)]

end Bjerknes.Numeric

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# Reading and printing binary64 numbers

Used by the programs that compare Fortran output with the definitions. `ofBits` gives the exact value
of a number written by Fortran. Errors and rounding estimates go through `toFloat`, so it takes part in
the decision to pass or fail; no proof uses it. `short` only prints.
-/

@[expose] public section

namespace Bjerknes.Numeric

/-- The exact value of a finite binary64 number given by its bits. -/
def ofBits (b : UInt64) : Option ℚ :=
  let e := ((b >>> 52) &&& 0x7ff).toNat
  let m := (b &&& 0xfffffffffffff).toNat
  let s : ℚ := if b >>> 63 == 1 then -1 else 1
  if e == 0x7ff then none
  else if e == 0 then some (s * m / 2 ^ 1074)
  else if 1075 ≤ e then some (s * (m + 2 ^ 52 : ℕ) * 2 ^ (e - 1075))
  else some (s * (m + 2 ^ 52 : ℕ) / 2 ^ (1075 - e))

def parseHex (w : String) : Option ℚ := do
  guard (w.length == 16)
  let n ← w.toList.foldlM (init := 0) fun n c => do
    let d ← if c.isDigit then some (c.toNat - 48)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none
    return 16 * n + d
  ofBits (UInt64.ofNat n)

def toFloat (q : ℚ) : Float :=
  -- Scale first, since numerator and denominator can exceed the range of `Float`.
  let shift := 80 + (q.den.log2 - q.num.natAbs.log2)
  (Float.ofInt (q * 2 ^ shift).floor).scaleB (-(shift : ℕ))

/-- Three significant digits. -/
def short (x : Float) : String :=
  if x == 0 then "0" else
    let e := x.log10.floor
    let m := (x / (10 : Float) ^ e * 100).round / 100
    s!"{(toString m).take 4}e{e.toInt64}"

end Bjerknes.Numeric

import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison

/-!
# Compare the adjustment to saturation in the draughts of OpenIFS with its definition

Usage: `lake env lean --run convection/Adjust.lean FILE.out...`, for files written by `adjust.F90`.

The definitions in `ConvectiveAdjustment.lean` contain the exponential function. Their formulas are repeated here with
200 binary digits after the point, as in `Bjerknes/Numeric/CloudFormulas.lean`. Nothing proves that this is correct.

The estimates follow the rounding errors through the two steps, as multiples of the relative rounding error `u`. They
are chosen to be safe, and are not proved.
-/

open Bjerknes.Numeric

def points : ℕ := 400

/-- Temperature and humidity with estimates of their rounding errors, and whether the cap acts. -/
structure State where
  (T q : Fix)
  (eT eq : Float)
  capped : Bool := false

/-- `surplus`, an estimate of its error, whether the cap acts, and the humidity of saturated air. -/
def surplus (r e₀ p Lv Ls : Fix) (f : Fix → Fix) (y : State) : Fix × Float × Bool × Fix :=
  let l := f y.T
  let over := e₀ * (l * overLiquid y.T + (1 - l) * overIce y.T) / p
  let x := least (dec (1 / 2)) over
  let s := humidity r x
  let (v, w) := (y.T - dec 32.19, y.T - dec (-0.7))
  let slope := l * (dec 17.502 * (zero - dec 32.19) * Lv / (v * v))
    + (1 - l) * (dec 22.587 * (zero - dec (-0.7)) * Ls / (w * w))
  let divisor := 1 + s * (1 / (1 - r * x)) * slope
  let z := (y.q - s) / divisor
  -- Relative error of the humidity at saturation: from rounding, and from the temperature.
  let T := y.T.float
  let rel := u * (20 + 4 * 22.6 * (T - 273.16).abs / (T - 32.19)) + 0.4 * y.eT
  (z, (y.eq + s.float * rel) / divisor.float + z.float.abs * (rel + 20 * u), dec (1 / 2) ≤ over, s)

def step (r e₀ p Lv Ls : Fix) (f : Fix → Fix) (y : State) : State :=
  let (z, ez, capped, _) := surplus r e₀ p Lv Ls f y
  let L := f y.T * Lv + (1 - f y.T) * Ls
  { T := y.T + L * z, q := y.q - z, capped := capped || y.capped
    eT := y.eT + L.float * (ez + 10 * u * z.float.abs) + 400 * u, eq := y.eq + ez + u * y.q.float }

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const := (← d.values path "const" 0 0 4).map dec
  let (e₀, r, Lv, Ls) := (const[0]!, const[1]!, const[2]!, const[3]!)
  let mut (still, mixed, ice, capped, back) := (0, 0, 0, 0, 0)
  -- Supersaturation at the end, where the cap does not act: points with a mix, those where some is left, and how much.
  let mut (partly, left, largest) := (0, 0, (0 : Float))
  for call in List.range 7 do
    let get (name : String) := d.values path name (call + 1) 0 points
    let (p, t₀, q₀, active, liquid) := (← get "p", ← get "t0", ← get "q0", ← get "active", ← get "liquid")
    let mut (T, q, eT, eq) := (#[], #[], #[], #[])
    for i in [0:points] do
      let y : State := { T := dec t₀[i]!, q := dec q₀[i]!, eT := 0, eq := 0 }
      let width : Fix := if [0, 4, 5].contains call then 23 else 38
      let f : Fix → Fix := if call == 6 && liquid[i]! == 1 then fun _ => 1 else liquidPart width
      let next := step r e₀ (dec p[i]!) Lv Ls f
      let (z, _) := surplus r e₀ (dec p[i]!) Lv Ls f y
      -- `KCALL` 0, 3 and 5 do not look at the flag.
      let works := ([0, 3, 5].contains call || active[i]! == 1) &&
        (if call == 1 || call == 6 then 0 < z else if call == 2 then z < 0 else true)
      if works then
        let y₁ := next y
        let y₂ := next y₁
        if 0 < f y.T && f y.T < 1 then mixed := mixed + 1
        if f y.T ≤ 0 then ice := ice + 1
        if y₂.capped then capped := capped + 1
        if (0 < z && y₁.q < y₂.q) || (z < 0 && y₂.q < y₁.q) then back := back + 1
        let (_, _, cap, s) := surplus r e₀ (dec p[i]!) Lv Ls f y₂
        unless cap || y₂.capped do
          let parts := [f y.T, f y₁.T, f y₂.T]
          let share := (y₂.q - s).float / s.float
          if parts.all (1 ≤ ·) && s < y₂.q then
            throw (.userError s!"{path}: KCALL = {call}, point {i}: supersaturation is left where all is liquid")
          if parts.any fun l => 0 < l && l < 1 then
            partly := partly + 1
            if share > 1e-9 then left := left + 1
            largest := max largest share
        T := T.push y₂.T.toRat; q := q.push y₂.q.toRat; eT := eT.push y₂.eT; eq := eq.push y₂.eq
      else
        -- Here the program must change nothing at all.
        still := still + 1
        T := T.push t₀[i]!; q := q.push q₀[i]!; eT := eT.push 0; eq := eq.push 0
    check rows path "CUADJTQ" s!"temperature, `KCALL = {call}`" (← get "t") T (eT[·]!)
    check rows path "CUADJTQ" s!"humidity, `KCALL = {call}`" (← get "q") q (eq[·]!)
  IO.println s!"{still} of {7 * points} points must stay as they are. Of the others, {mixed} start with a mix of \
    liquid and ice and {ice} with ice only. At {capped} the cap on the vapour pressure acts. At {back} the second step \
    goes back.\n\nWhere all is liquid and the cap does not act, no supersaturation is left. With a mix of liquid and \
    ice before, between or after the steps, some is left at {left} of {partly} points. The humidity is up to \
    {short (100 * largest)} % above saturation.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

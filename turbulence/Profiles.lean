import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the drag of small hills and the height of the boundary layer in OpenIFS with their definitions

Usage: `lake env lean --run turbulence/Profiles.lean FILE.out...`, for files written by `profiles.F90`.

The formulas of `SmallHills.lean` and `BoundaryLayerHeight.lean` are repeated with 200 binary digits after the point.
Nothing proves that this is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are
not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- A decimal number that the program writes in single precision: the nearest one with 24 binary digits. `e` is its
binary exponent. -/
def single (x : ℚ) (e : ℤ) : ℚ := (round (x * 2 ^ (23 - e)) : ℚ) / 2 ^ (23 - e)

/-- `a ^ b` for positive `a` and any `b`. `Fix.log` is for numbers up to `e`. -/
def anyPower (a : Approx) (b : ℚ) : Approx :=
  let log := if a.val ≤ 1 then Fix.log a.val else -Fix.log (1 / a.val)
  let y := Fix.exp (log * dec b)
  Approx.round y (1.25 * (toFloat b).abs * size y * a.err / size a.val) 4

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let x := (← d.values path "const" 0 0 5).map exact
  let (g, cp, r, least, α) := (x[0]!, x[1]!, x[2]!, x[3]!, x[4]!)
  let (k₁, kf) := (exact (single 0.003 (-9)), exact (single 0.00035 (-12)))
  let (n₁, n₂) := (-single 1.9 0, -single 2.8 1)
  let factor := α * exact (single 0.005 (-8)) * exact (single 0.6 (-1)) * exact (single 2.109 1)
    * (anyPower k₁ (n₁ - n₂) / (exact (single 0.00102 (-10)) * anyPower kf n₁))
  let mut (free, weak, low) := (0, 0, 0)
  for i in List.range 160 do
    let col := i + 1
    let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
    let test (routine text name : String) (w : Array Approx) (limit : Float := estimateLimit) : IO Unit := do
      check rows path routine text (← d.values path name col 0 w.size) (w.map (·.val.toRat))
        (fun k => 2 * w[k]!.err) limit
    let (u, v, t, q, φ) := (← get "um", ← get "vm", ← get "t", ← get "q", ← get "geo")
    let σ := (← get "sigma" 1)[0]!
    let wind (k : ℕ) := max least (u[k]! * u[k]! + v[k]! * v[k]!)
    test "VDFTOFDC" "drag of small hills" "drag" <| (Array.range layers).map fun k =>
      let z := φ[k]! / g
      if z ≤ 5000 then
        factor * (σ * σ) * sqrt (wind k) * exp (-anyPower (z / 1500) (3 / 2)) * anyPower z (-single 1.2 0)
      else 0
    let static (k : ℕ) := cp * t[k]! * (1 + r * q[k]!) + φ[k]!
    let bottom := static (layers - 1) + lit 1e-10
    -- From the ground up: the number in the layer below, and the height if it is found.
    let mut (below, height) := ((0 : Approx), (none : Option Approx))
    for k in (List.range (layers - 1)).reverse do
      if height.isNone then
        if u[k]! * u[k]! + v[k]! * v[k]! < least then weak := weak + 1
        let R := (φ[k]! - φ[layers - 1]!) * ((static k - bottom) / (static k - φ[k]!)) / wind k
        if exact (1 / 4) < R then
          if k + 2 == layers then low := low + 1
          height := some (((R - exact (1 / 4)) * φ[k + 1]! + (exact (1 / 4) - below) * φ[k]!) / ((R - below) * g))
        else below := R
    if height.isNone then free := free + 1
    -- The static energies are almost equal, so the rounding errors of their difference are larger.
    test "VDFDPBL" "height of the boundary layer" "pbl" #[height.getD 1000] (limit := 1e-9)
  IO.println s!"In {free} columns no layer is above 1/4. In {low} columns the first layer above the lowest one \
    is. In {weak} of the layers that the search visits the wind counts as 0.1 m/s.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

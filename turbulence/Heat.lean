import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the mixing of heat and water in OpenIFS with its definition

Usage: `lake env lean --run turbulence/Heat.lean FILE.out...`, for files written by `heat.F90`.

The formulas of `HeatDiffusion.lean` are repeated with 200 binary digits after the point. Nothing proves that this is
correct. The estimates of the rounding errors are those of `RunningError.lean`. They are not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- Kinds of surface in a column. Kind 6, counted from 0, is snow under high vegetation. -/
def kinds : ℕ := 9

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const := (← d.values path "const" 0 0 3).map exact
  let (g, sublimation) := (const[0]!, const[2]!)
  let mut (negative, still, after, lifted, worst) := (0, 0, 0, 0, (0 : Float))
  for run in [0, 1, 2, 3] do
    let dt := exact (← d.values path "step" run 0 1)[0]!
    let s := lit 1.5 * dt
    for i in List.range 40 do
      let col := 40 * run + i + 1
      let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
      let test (text name : String) (w : Array Approx) : IO Unit := do
        -- The rates are small differences of large static energies, so the estimates are larger than usual.
        check rows path "VDFDIFH" text (← d.values path name col 0 w.size) (w.map (·.val.toRat))
          (fun k => 2 * w[k]!.err) (limit := 1e-9)
      let all (f : ℕ → Approx) := (Array.range layers).map f
      let tiles (f : ℕ → Approx) := (Array.range kinds).map f
      let ph ← get "ph" (layers + 1)
      -- `lift[k]` is the flux between layers `k` and `k + 1`, `PMFLX(JL,JK)` with `JK = k + 1`.
      let lift := (← get "mf" (layers + 1)).extract 1 (layers + 1)
      let mix ← get "cfh"
      let r (k : ℕ) := g * s / (ph[k + 1]! - ph[k]!)
      let inner (k : ℕ) := k + 1 < layers
      let sub (k : ℕ) := if k == 0 then 0 else -(mix[k - 1]! + lift[k - 1]!) * r k
      let sup (k : ℕ) := if inner k then -mix[k]! * r k else 0
      let diag (k : ℕ) := 1 + ((if k == 0 then 0 else mix[k - 1]!) + (if inner k then mix[k]! + lift[k]! else 0)) * r k
      -- The solution for the flux `J` into the ground.
      let new (old before air : Array Approx) (J : Approx) := tridiagonal layers sub diag sup fun k =>
        old[k]! + s * before[k]! + ((if inner k then lift[k]! * air[k]! else -J)
          - if k == 0 then 0 else lift[k - 1]! * air[k - 1]!) * r k
      let share ← get "fr" kinds
      let total (flux : Array Approx) := (List.range kinds).foldl (fun a j => a + share[j]! * flux[j]!) (0 : Approx)
      let snow := exact (← d.values path "evap" col 0 1)[0]!
      let skin ← get "tskti" kinds
      -- Static energy. The evaporation of snow takes none, because by default the heat capacity does not depend on
      -- vapour.
      let (old, before, air) := (← get "sl", ← get "slge", (← get "slu" (layers + 1)).extract 1 (layers + 1))
      let first := (new old before air 0)[layers - 1]!
      let (speed, ground) := (← get "cfhti" kinds, ← get "cptsti" kinds)
      let heat := tiles fun j => speed[j]! * (first - ground[j]!)
      let x := new old before air (total heat)
      test "static energy for the longer step" "tdif" x
      test "rate of static energy" "slgevdf" (all fun k => (x[k]! - old[k]!) / s - before[k]!)
      test "flux of heat into the ground" "ssh" heat
      test "rate of the skin temperature" "tsktite" <|
        tiles fun j => (skin[j]! + lit 0.01 * heat[j]! - skin[j]!) / s
      -- Water.
      let (old, before, air) := (← get "qt", ← get "qte", (← get "qtu" (layers + 1)).extract 1 (layers + 1))
      let first := (new old before air (share[6]! * snow))[layers - 1]!
      let (speed, ground) := (← get "cfqti" kinds, ← get "qsti" kinds)
      let flux (a b : Array Approx) := tiles fun j => speed[j]! * (a[j]! * first - b[j]! * ground[j]!)
      let water := flux (← get "cairti" kinds) (← get "csatti" kinds)
      let x := new old before air (total water + share[6]! * snow)
      let only (j : ℕ) (a : Approx) := if j == 6 then a else 0
      test "water for the longer step" "qdif" x
      test "rate of water" "qtevdf" (all fun k => (x[k]! - old[k]!) / s - before[k]!)
      test "flux of water into the ground" "jq" (tiles fun j => water[j]! + only j snow)
      test "the same without stress of the plants" "jqu" (flux (← get "cairtiu" kinds) (← get "csattiu" kinds))
      test "flux of latent heat" "slh" (tiles fun j => 2500000 * water[j]! + only j (snow * sublimation))
      let rising := (List.range (layers - 1)).any fun k => 0 < lift[k]!
      if rising then lifted := lifted + 1
      let low := x.foldl (fun a b => Min.min a (toFloat b.val.toRat)) 0
      if low < 0 then negative := negative + 1
      if low < 0 ∧ !rising then still := still + 1
      worst := Min.min worst low
      if (List.range layers).any fun k => old[k]! + 2 * x[k]! < 0 then after := after + 1
  IO.println s!"Updraughts in {lifted} of 160 columns. The water for the longer step is negative somewhere in \
    {negative} columns, {still} of them without updraughts, down to -{short (-worst)} kg/kg, and the water after the \
    step in {after}.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

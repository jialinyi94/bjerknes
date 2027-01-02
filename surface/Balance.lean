import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the energy balance of the surface in OpenIFS with its definition

Usage: `lake env lean --run surface/Balance.lean FILE.out...`, for files written by `balance.F90`.

The formulas of `SurfaceBalance.lean` are repeated with 200 binary digits after the point. Nothing proves that this is
correct. The estimates of the rounding errors are those of `RunningError.lean`. They are not proved.
-/

open Bjerknes.Numeric Approx

def kinds : ℕ := 9

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let c := (← d.values path "const" 0 0 6).map exact
  let (evaporation, sublimation, sigma) := (c[1]!, c[2]!, c[3]!)
  let mut (close, least) := (0, (1e9 : Float))
  for i in List.range 160 do
    let col := i + 1
    let get (name : String) := return (← d.values path name col 0 kinds).map exact
    let one (name : String) := return exact (← d.values path name col 0 1)[0]!
    let test (text name : String) (w : Array Approx) (limit : Float := 1e-10) : IO Unit := do
      check rows path "SURFSEB_CTL" text (← d.values path name col 0 w.size) (w.map (·.val.toRat))
        (fun k => 2 * w[k]!.err) limit
    let all (f : ℕ → Approx) : Array Approx := (Array.range kinds).map f
    let (share, heat, water, air, wet) := (← get "fr", ← get "chu", ← get "cqu", ← get "al", ← get "as")
    let (sat, rise, old, static) := (← get "qsk", ← get "dqs", ← get "tsk", ← get "ssk")
    let (conduct, deep, light) := (← get "lamsk", ← get "tsrf", ← get "ssr")
    let (longwave, seen, emissivity, ice) := (← one "slr", ← one "tskrad", ← one "emis", ← one "hlice")
    let (slopeS, baseS, slopeQ, baseQ) := (← one "asl", ← one "bsl", ← one "aql", ← one "bql")
    let emit := 4 * emissivity * sigma * (seen * seen * seen)
    let frozen := lit 1e-9 < ice
    let latent (j : ℕ) := if j == 1 ∨ j == 4 ∨ (j == 8 ∧ frozen) then sublimation else evaporation
    -- Low vegetation, also when wet, lets one part of the sunlight through, high vegetation another.
    let sun := all fun j => light[j]! *
      (if j == 2 ∨ j == 3 then exact 1 - c[4]! else if j == 5 ∨ j == 6 then exact 1 - c[5]! else exact 1)
    let inverse := all fun j => old[j]! / static[j]!
    let dry := all fun j => water[j]! * wet[j]! * rise[j]! * inverse[j]!
    let vapour := all fun j => water[j]! * air[j]!
    let fixed := all fun j => water[j]! * wet[j]! * (sat[j]! - rise[j]! * old[j]!)
    let loss := all fun j => (emit + conduct[j]!) * inverse[j]! + heat[j]! + latent j * dry[j]!
    let gain := all fun j => sun[j]! + longwave + emit * seen + conduct[j]! * deep[j]! + latent j * -fixed[j]!
    -- The static energy of the skin is `a * S + q * Q + e`.
    let a := all fun j => heat[j]! / loss[j]!
    let q := all fun j => latent j * vapour[j]! / loss[j]!
    let e := all fun j => gain[j]! / loss[j]!
    let mean (f : ℕ → Approx) := (List.range kinds).foldl (fun s j => s + share[j]! * f j) (0 : Approx)
    let hS := mean fun j => heat[j]! - heat[j]! * a[j]!
    let hQ := mean fun j => -(heat[j]! * q[j]!)
    let h₀ := mean fun j => -(heat[j]! * e[j]!)
    let wS := mean fun j => -(dry[j]! * a[j]!)
    let wQ := mean fun j => vapour[j]! - dry[j]! * q[j]!
    let w₀ := mean fun j => -(dry[j]! * e[j]!) - fixed[j]!
    let restS := baseS * hS + baseQ * hQ + h₀
    let restQ := baseS * wS + baseQ * wQ + w₀
    let det := (1 - slopeS * hS) * (1 - slopeQ * wQ) - slopeQ * hQ * (slopeS * wS)
    let newS := slopeS * ((slopeQ * hQ * restQ + restS * (1 - slopeQ * wQ)) / det) + baseS
    let newQ := slopeQ * ((restS * (slopeS * wS) + (1 - slopeS * hS) * restQ) / det) + baseQ
    test "static energy of the lowest layer" "sl" #[newS]
    test "water of the lowest layer" "ql" #[newQ]
    let energy := all fun j => a[j]! * newS + q[j]! * newQ + e[j]!
    let skin := all fun j => energy[j]! * inverse[j]!
    test "static energy of the skin" "sskn" energy
    test "skin temperature" "tskn" skin
    -- The program does not take the difference of the two energies.
    let flux := all fun j => (heat[j]! - heat[j]! * a[j]!) * newS + -(heat[j]! * q[j]!) * newQ + -(heat[j]! * e[j]!)
    let vapours := all fun j => -(dry[j]! * a[j]!) * newS + (vapour[j]! - dry[j]! * q[j]!) * newQ
      + (-(dry[j]! * e[j]!) - fixed[j]!)
    test "flux of dry static energy" "js" flux
    test "flux of heat" "ssh" flux
    test "flux of water" "jq" vapours
    test "flux of latent heat" "slh" (all fun j => latent j * vapours[j]!)
    let average := mean fun j => skin[j]!
    let more := 4 * emissivity * sigma * (average * average * average)
    test "net longwave radiation" "str" (all fun j => longwave - more * (skin[j]! - average))
    -- Over open water and lakes this is a small difference times 1e10.
    let down := all fun j => conduct[j]! * (skin[j]! - deep[j]!)
    let got ← d.values path "g0" col 0 kinds
    for (text, water, limit) in [("heat conducted down", false, 1e-10),
        ("the same over open water and lakes", true, 1e-2)] do
      let which := (List.range kinds).filter fun j => (j == 0 ∨ j == 8 : Bool) == water
      let w : Array Approx := which.toArray.map (down[·]!)
      check rows path "SURFSEB_CTL" text (which.toArray.map (got[·]!)) (w.map (·.val.toRat))
        (fun k => 2 * w[k]!.err) limit
    least := Min.min least (toFloat det.val.toRat)
    let present := (List.range kinds).filter fun j => decide ((0 : Approx) < share[j]!)
    if present.all fun i => present.all fun j =>
        decide ((latent i - latent j) * (water[j]! * wet[j]! * rise[j]!) ≤ emit + conduct[j]!) then close := close + 1
  IO.println s!"The smallest determinant is {least}. \
    The condition on the latent heats holds in {close} of 160 cells.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

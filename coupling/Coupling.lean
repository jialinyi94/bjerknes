import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison
import Bjerknes.Physics.Coupling

/-!
# Compare the coupling of physics and dynamics in OpenIFS with its definitions

Usage: `lake env lean --run coupling/Coupling.lean FILE.out...`, for files written by `driver.F90`.

The definitions in `Coupling.lean` hold for any field. Here they are evaluated with fractions, on exactly the numbers
that the routines read. `SLTEND` also calls the check for supersaturation, which contains the exponential function; for
it `CloudFormulas.lean` repeats the formulas with 200 binary digits after the point.

The estimates are multiples of the relative rounding error `u`, chosen to be safe. They are not proved.
-/

open Bjerknes.Physics Bjerknes.Numeric

def levels : ℕ := 137
def columns : List ℕ := (List.range 20).map (5 * · + 1)
/-- The variables `a` to `j`: wind, temperature, vapour, cloudy area, ozone, liquid, ice, rain, snow. `GPADDSLPHY` and
`SLTEND` treat the first six as slow. -/
def names : List String := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"]
def averaged : ℕ := 6

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 7
  let fix (i : ℕ) := Fix.ofRat const[i]!
  let dt := const[5]!
  let float (x : ℚ) := (toFloat x).abs
  let mut acts := #[0, 0, 0]
  -- For the rates that `SLTEND` adds, all steps and columns together, by variable: results, exact values and estimates.
  let mut rates : Array (Array ℚ × Array ℚ × Array Float) := Array.replicate 10 (#[], #[], #[])
  for n in [1, 2, 3] do
    let first := n == 1
    let w := (← d.values path "weight" 0 n 1)[0]!
    for c in columns do
      let p ← d.values path "p" c 0 levels
      -- For each variable: the state before, the sum of all rates, what `SLTEND` adds before the check, and its size.
      let mut before := #[]
      let mut sums := #[]
      let mut added := #[]
      let mut sizes := #[]
      for (v, j) in names.zipIdx do
        let get (name : String) := d.values path s!"{name}{n}{v}" c 0 levels
        let check (routine quantity : String) (got want : Array ℚ) (estimate : ℕ → Float) :=
          check rows path routine quantity got want estimate
        let all (f : ℕ → ℚ) := (Array.range levels).map f
        let old ← get "old"
        let new ← get "new"
        let dyn ← get "dyn"
        check "GPMKTEND" "rate of the dynamics" dyn (all fun k => tendency dt new[k]! old[k]!) fun k =>
          4 * u * float dyn[k]!
        let (rad, vdf, con, sat) := (← get "rad", ← get "vdf", ← get "con", ← get "sat")
        let sum ← get "all"
        check "STATE_INCREMENT" "sum of the rates" sum
          (all fun k => processes dt old[k]! dyn[k]! ([rad, vdf, con, sat].map fun a _ => a[k]!))
          fun k => 5 * u * (float dyn[k]! + float rad[k]! + float vdf[k]! + float con[k]! + float sat[k]!)
        check "STATE_UPDATE" "state" (← get "now") (all fun k => stateUpdate dt old[k]! sum[k]!) fun k =>
          3 * u * (float old[k]! + float (dt * sum[k]!))
        let slow ← get "slow"
        let departure ← get "dep"
        if j < averaged then
          check "GPADDSLPHY" "slow part, times the time step" departure (all fun k => saveSlow dt slow[k]! first)
            fun k => 2 * u * float departure[k]!
        -- The fast processes are turbulence and the saturation adjustment.
        let part := all fun k => if j < averaged then slowPart sum[k]! (vdf[k]! + sat[k]!) dyn[k]! else 0
        let size (k : ℕ) := float sum[k]! + float vdf[k]! + float sat[k]! + float dyn[k]!
        if j < averaged then
          check "SLTEND" "slow part" (← get "sav") part fun k => 5 * u * size k
        before := before.push old
        sums := sums.push sum
        added := added.push <| all fun k => if j < averaged then averaging w dt part[k]! departure[k]! first else 0
        sizes := sizes.push <| (Array.range levels).map fun k =>
          -- In the first step nothing is added, exactly.
          if j < averaged && !first then size k + float (departure[k]! / dt) else 0
      let active (k : ℕ) : Bool := const[6]! ≤ k + 1
      -- The check for supersaturation sees the state that all rates together lead to.
      let adjusted := (Array.range levels).map fun k =>
        let state (j : ℕ) : Fix := .ofRat (stateUpdate dt (before[j]!)[k]! ((sums[j]!)[k]! + (added[j]!)[k]!))
        if active k then supersaturationCheck ⟨fix 0, fix 1, .ofRat p[k]!, fix 2, fix 3, fix 4⟩ (dec 1e-14)
          (state 3) (state 4) (state 2) false else Array.replicate 5 0
      let moist (k : ℕ) : Bool := (adjusted[k]!)[1]!.raw != 0
      acts := acts.modify (n - 1) (· + ((List.range levels).filter moist).length)
      for (v, j) in names.zipIdx do
        let ten ← d.values path s!"ten{n}{v}" c 0 levels
        check rows path "STATE_INCREMENT" "sum after `SLTEND`" (← d.values path s!"sum{n}{v}" c 0 levels)
          ((Array.range levels).map fun k => processes dt (before[j]!)[k]! (sums[j]!)[k]! [fun _ => ten[k]!]) fun k =>
            2 * u * (float (sums[j]!)[k]! + float ten[k]!)
        let change (k : ℕ) : ℚ := match j with
          | 2 => (adjusted[k]!)[0]!.toRat
          | 3 => (adjusted[k]!)[1]!.toRat
          | 4 => (adjusted[k]!)[2]!.toRat
          | 6 => (adjusted[k]!)[3]!.toRat
          | 7 => (adjusted[k]!)[4]!.toRat
          | _ => 0
        let vapour (k : ℕ) := float ((before[3]!)[k]! / dt)
        let want := (Array.range levels).map fun k => (added[j]!)[k]! + change k / dt
        let estimate (k : ℕ) : Float :=
          let check : Float := if change k == 0 then 0 else match j with
            | 2 => 600000 * u * vapour k
            | 4 => 200 * u / toFloat dt
            | _ => 200 * u * vapour k
          8 * u * (sizes[j]!)[k]! + check
        rates := rates.modify j fun (x, y, z) => (x ++ ten, y ++ want, z ++ (Array.range levels).map estimate)
  for (what, j) in ["wind", "wind", "temperature", "vapour", "cloudy area", "ozone", "liquid", "ice", "rain and snow",
      "rain and snow"].zipIdx do
    let (got, want, estimates) := rates[j]!
    check rows path "SLTEND" s!"added rate: {what}" got want (fun k => estimates[k]!) (limit := 1e-9)
  IO.println s!"The check for supersaturation acts at {acts[0]!}, {acts[1]!} and {acts[2]!} points of the three time \
    steps, of {levels * columns.length} each.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

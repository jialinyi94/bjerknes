import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison
import Bjerknes.Physics.ConvectionTendency
import Bjerknes.Physics.ConvectiveMomentum

/-!
# Compare the tendencies of the convection scheme in OpenIFS with their definitions

Usage: `lake env lean --run convection/Convection.lean FILE.out...`, for files written by `driver.F90`.

The definitions in `ConvectionColumn.lean`, `ConvectionTendency.lean` and `ConvectiveMomentum.lean` hold for any field. Here they are evaluated
with fractions, on exactly the numbers that the routines read. Only the latent heat is given separately: the program
takes a mean between those of condensation and of sublimation, weighted by `liquidPart` from `CloudFormulas.lean`.

The estimates follow the rounding errors through the layers, as multiples of the relative rounding error `u`. They are
chosen to be safe, and are not proved.
-/

open Bjerknes.Physics Bjerknes.Numeric

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)

/-- Bounds for the errors of the new values, from the top down. `size` bounds the terms in the right-hand side. -/
def errors (c : ConvectionColumn ℚ) (dt : ℚ) (size : ℕ → Float) (n : ℕ) : Array Float := Id.run do
  let mut out := #[]
  for k in [0:n] do
    let a := toFloat (dt / c.mass k * c.flux k)
    let b := (toFloat (c.diag dt k)).abs
    let above := if k == 0 then 0 else out[k - 1]! + 8 * u * (toFloat (c.new dt (k - 1))).abs
    out := out.push ((12 * u * size k + a.abs * above) / b + 8 * u * (toFloat (c.new dt k)).abs)
  return out

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 6
  let (cp, lv, ls, lf, g, dt) := (const[0]!, const[1]!, const[2]!, const[3]!, const[4]!, const[5]!)
  let float (x : ℚ) := (toFloat x).abs
  let mut downward := 0
  for c in columns do
    let get (name : String) := d.values path name c 0 layers
    let ph ← d.values path "ph" c 0 (layers + 1)
    let geoh ← d.values path "geoh" c 0 (layers + 1)
    let (t, q, th, qh) := (← get "t", ← get "q", ← get "th", ← get "qh")
    let (mfu, mfd, mfus, mfds) := (← get "mfu", ← get "mfd", ← get "mfus", ← get "mfds")
    let (mfuq, mfdq, mful, dmfup) := (← get "mfuq", ← get "mfdq", ← get "mful", ← get "dmfup")
    let (plude, liquid, ice) := (← get "plude", ← get "liquid", ← get "ice")
    let (rain, snow, glac, melt) := (← get "rain", ← get "snow", ← get "glac", ← get "melt")
    let (tent0, tenq0) := (← get "tent0", ← get "tenq0")
    let top := (← d.values path "top" c 0 1)[0]!.num.toNat
    -- The array index of layer 0, the one above the top of the cloud; beyond the last layer if there is no convection.
    let first := if top == 0 then layers else top - 2
    let n := layers - first
    -- Beyond the ground every flux is zero.
    let at' (a : Array ℚ) (k : ℕ) : ℚ := a.getD (first + k) 0
    let latent := (Array.range layers).map fun k =>
      let w := (liquidPart (dec 38) (dec t[k]!)).toRat
      w * lv + (1 - w) * ls
    let s : Draughts ℚ := {
      mass := fun k => (at' ph (k + 1) - at' ph k) / g
      T := at' t, Th := at' th, q := at' q, qh := at' qh, geo := at' geoh
      flux := fun k => at' mfu k + at' mfd k
      dry := fun k => at' mfus k + at' mfds k
      moist := fun k => at' mfuq k + at' mfdq k
      water := at' mful, formed := at' dmfup, given := at' plude, givenLiquid := at' liquid, givenIce := at' ice
      rain := at' rain, snow := at' snow, freezing := at' glac, melting := at' melt, latent := at' latent }
    downward := downward + ((List.range n).filter fun k => s.flux k < 0).length
    let level (k : ℕ) (x y z : ℕ → Float) : Float := x k + (float (at' mfu k) + float (at' mfd k)) * (y k + z k)
    let sizeT (k : ℕ) : Float :=
      let l := fun k => level k (fun k => float (at' mfus k) + float (at' mfds k))
        (fun k => 2 * float cp * (float (s.Th k) + float (s.T (k - 1)))) (fun k => 4 * float (s.geo k))
      float (s.T k) + float (dt / (cp * s.mass k)) * (l k + l (k + 1)
        + float lf * (float (s.freezing k) + float (s.melting k))
        + float ls * (float (s.water k) + float (s.water (k + 1)) + float (s.formed k) + float (s.givenLiquid k)
          + float (s.rain k) + float (s.givenIce k) + float (s.snow k)))
    let sizeQ (k : ℕ) : Float :=
      let l := fun k => level k (fun k => float (at' mfuq k) + float (at' mfdq k) + float (s.water k))
        (fun k => 2 * float (s.qh k)) (fun k => 2 * float (s.q (k - 1)))
      float (s.q k) + float (dt / s.mass k) * (l k + l (k + 1) + float (s.given k) + float (s.formed k)
        + float (s.rain k) + float (s.snow k))
    unless (← get "enth").toList.take first |>.all (· == 0) do
      throw (.userError s!"{path}: `PENTH` is not zero outside of convection in column {c}")
    for (quantity, eq, size, before, name) in
        [("temperature", s.heat cp lv ls lf, sizeT, tent0, "tent"), ("humidity", s.vapour, sizeQ, tenq0, "tenq")] do
      let errs := errors eq dt size n
      let rate (k : ℕ) : ℚ := if k < first then 0 else (eq.new dt (k - first) - eq.old (k - first)) / dt
      let rates := (Array.range layers).map rate
      let bound (k : ℕ) : Float := if k < first then 0 else
        errs[k - first]! / toFloat dt + 4 * u * (float rates[k]! + float before[k]!)
      -- Without convection, and above it, nothing may change.
      let got ← get name
      unless (List.range first).all fun k => got[k]! == before[k]! do
        throw (.userError s!"{path}: {quantity} changes outside of convection in column {c}")
      if n != 0 then
        check rows path "CUDTDQN" s!"rate of change of {quantity}" got (rates.zipWith (· + ·) before) bound
        if quantity == "temperature" then
          check rows path "CUDTDQN" "`PENTH`, the part of convection" (← get "enth") rates bound
    for (name, old, windUp, windDown) in [("tenu", "ue", "uu", "ud"), ("tenv", "ve", "vu", "vd")] do
      let (old, windUp, windDown) := (← get old, ← get windUp, ← get windDown)
      let (got, before) := (← get name, ← get (name ++ "0"))
      let w : DraughtWind ℚ := {
        mass := s.mass, up := at' mfu, down := at' mfd, windUp := at' windUp, windDown := at' windDown, old := at' old }
      let level (k : ℕ) : Float := float (w.up k * w.windUp k) + float (w.down k * w.windDown k)
      let errs := errors w.column dt (fun k => float (w.old k) + float (dt / w.mass k) * (level k + level (k + 1))) n
      let rates := (Array.range layers).map fun k => if k < first then 0 else w.tendency dt (k - first)
      unless (List.range first).all fun k => got[k]! == before[k]! do
        throw (.userError s!"{path}: the wind changes outside of convection in column {c}")
      if n != 0 then
        check rows path "CUDUDV" s!"rate of change of the wind, {if name == "tenu" then "`PTENU`" else "`PTENV`"}" got
          (rates.zipWith (· + ·) before) fun k => if k < first then 0 else
            errs[k - first]! / toFloat dt + 4 * u * (float rates[k]! + float before[k]!)
  IO.println s!"The net mass flux is downward at {downward} levels.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

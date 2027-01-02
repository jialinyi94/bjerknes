import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the air between the layers in the convection scheme of OpenIFS with its definition

Usage: `lake env lean --run convection/Halves.lean FILE.out...`, for files written by `halves.F90`.

The formulas of `HalfLevels.lean` and `ConvectiveAdjustment.lean` are repeated with 200 binary digits after the point.
Nothing proves that this is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are
not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 6
  let c := const.map exact
  let (e₀, r, Lv, Ls, cp) := (c[0]!, c[1]!, c[2]!, c[3]!, c[4]!)
  let high := const[5]!.num.toNat
  let mut (adjusted, above, dry, over, model) := (0, 0, 0, 0, 0)
  for col in columns do
    let get (name : String) := return (← d.values path name col 0 layers).map exact
    let (t, q, qs, geo) := (← get "ten", ← get "qen", ← get "qs", ← get "geo")
    let edges (name : String) := return (← d.values path name col 0 (layers + 1)).map exact
    let (ph, gh) := (← edges "ph", ← edges "geoh")
    let mut (T, Q, S) := (#[t[0]!], #[q[0]!], #[(0 : Approx)])
    -- Here levels count from 0, one less than in the Fortran.
    for k in [1:layers] do
      let (a, b) := (cp * t[k - 1]! + geo[k - 1]!, cp * t[k]! + geo[k]!)
      let lowest := k + 1 == layers
      let y := ((if lowest then b else max a b) - gh[k]!) / cp
      if b < a && !lowest then above := above + 1
      if high ≤ k + 1 && k + 2 < layers then
        adjusted := adjusted + 1
        let adjust := fun y => (adjustStep e₀ r Lv Ls ph[k]! liquid y).1
        let (y, s) := adjust (adjust (y, qs[k - 1]!))
        let h := min q[k - 1]! qs[k - 1]! + (s - qs[k - 1]!)
        if h < 0 then
          dry := dry + 1
          if col % 2 == 1 then model := model + 1
        if qs[k - 1]! < q[k - 1]! then over := over + 1
        T := T.push y; S := S.push s; Q := Q.push (max h 0)
      else
        T := T.push y; S := S.push qs[k - 1]!; Q := Q.push (if lowest then q[k]! else q[k - 1]!)
    for (name, text, w) in [("th", "temperature", T), ("qh", "humidity", Q), ("qsh", "humidity at saturation", S),
        ("tu", "temperature, updraught", T), ("qu", "humidity, updraught", Q), ("td", "temperature, downdraught", T),
        ("qd", "humidity, downdraught", Q)] do
      check rows path "CUININ" text (← d.values path name col 0 layers) (w.map (·.val.toRat)) (fun i => 2 * w[i]!.err)
    -- The draughts begin with the wind of the layer above, and without cloud water.
    for (name, from_) in [("uu", "uen"), ("vu", "ven"), ("ud", "uen"), ("vd", "ven")] do
      let w ← d.values path from_ col 0 layers
      unless (← d.values path name col 0 layers) == (Array.range layers).map fun k => w[k - 1]! do
        throw (.userError s!"{path}: column {col}: wrong wind {name}")
    for name in ["lu", "lab"] do
      unless (← d.values path name col 0 layers).all (· == 0) do
        throw (.userError s!"{path}: column {col}: {name} is not zero")
  IO.println s!"The adjustment is used at {adjusted} boundaries. At {over} of them the layer above is supersaturated, \
    and at {dry} the humidity would be negative, {model} of them in the columns with the saturation of the model. At \
    {above} of {columns.length * (layers - 2)} boundaries the layer above has the larger dry static energy.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

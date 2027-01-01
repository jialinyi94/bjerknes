import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison

/-!
# Compare the start of the downdraught in OpenIFS with its definition

Usage: `lake env lean --run convection/Start.lean FILE.out...`, for files written by `start.F90`.

The formulas of `Downdraught.lean` and, for the evaporation, of `ConvectiveAdjustment.lean` are repeated with 200 binary
digits after the point. Nothing proves that this is correct. The search for the level is written here.

The estimates are multiples of the relative rounding error `u`. They are chosen to be safe, and are not proved.
-/

open Bjerknes.Numeric

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)

/-- One step of `ConvectiveAdjustment.lean` for a mix down to -38 °C. -/
def step (r e₀ p Lv Ls : Fix) (y : Fix × Fix) : Fix × Fix :=
  let (T, q) := y
  let l := liquidPart 38 T
  let x := least (dec (1 / 2)) (e₀ * overMixed 38 T / p)
  let s := humidity r x
  let (v, w) := (T - dec 32.19, T - dec (-0.7))
  let slope := l * (dec 17.502 * (zero - dec 32.19) * Lv / (v * v))
    + (1 - l) * (dec 22.587 * (zero - dec (-0.7)) * Ls / (w * w))
  let z := (q - s) / (1 + s * (1 / (1 - r * x)) * slope)
  (T + (l * Lv + (1 - l) * Ls) * z, q - z)

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const := (← d.values path "const" 0 0 8).map dec
  let (e₀, r, Lv, Ls) := (const[0]!, const[1]!, const[2]!, const[3]!)
  let (cp, condense, sublime, part) := (const[4]!, const[5]!, const[6]!, const[7]!)
  let mut (started, later, light, dry) := (0, 0, 0, 0)
  for c in columns do
    let get (name : String) := return (← d.values path name c 0 layers).map dec
    let one (name : String) := return (← d.values path name c 0 1)[0]!
    let (ph, gh) := (← d.values path "ph" c 0 (layers + 1), ← d.values path "geoh" c 0 (layers + 1))
    let (th, qh, t, qs, geo, tu, qu) := (← get "th", ← get "qh", ← get "t", ← get "qs", ← get "geo", ← get "tu",
      ← get "qu")
    let (top, base) := ((← one "top").num.toNat, (← one "base").num.toNat)
    let active := (← one "active") == 1
    let rain := dec (← one "rain0")
    -- The level with the smallest static energy of saturated air, of the levels 3 to KLEV - 2, counted from 1.
    let energy (k : ℕ) : Fix := let l := liquidPart 38 t[k - 1]!
      cp * t[k - 1]! + geo[k - 1]! + (l * condense + (1 - l) * sublime) * qs[k - 1]!
    let lowest := (List.range (layers - 4)).foldl (fun b k => if energy (k + 3) < energy b then k + 3 else b) 3
    let m := part * dec (← one "mfub")
    let mut found : Option (ℕ × Fix × Fix × Fix) := none
    for k in [3:layers - 2] do
      if active && 0 < rain && found.isNone && top < k && k < base && lowest ≤ k then
        let (T, q) := (th[k - 1]!, qh[k - 1]!)
        let y := step r e₀ (dec ph[k - 1]!) Lv Ls (T, q)
        -- Only evaporation.
        let (T', q') := if q < y.2 then step r e₀ (dec ph[k - 1]!) Lv Ls y else (T, q)
        let (a, b) := ((tu[k - 1]! + T') / 2, (qu[k - 1]! + q') / 2)
        if a * (1 + r * b) < T * (1 + r * q) then
          if 10 * (m * (q' - q)) < rain then found := some (k, a, b, q' - q) else dry := dry + 1
        else light := light + 1
    let level := match found with | some (k, _) => k | none => layers + 1
    unless (← one "first") == level && (← one "down") == if found.isSome then 1 else 0 do
      throw (.userError s!"{path}: column {c}: the downdraught starts at a wrong level")
    if found.isSome then started := started + 1
    if found.isSome && lowest < level && top + 1 < level then later := later + 1
    -- Where nothing starts, the numbers must stay as they were.
    let compare (name text : String) (before : ℚ) (row : ℕ) (value : Fix) (e : Float) := do
      let want := (Array.range layers).map fun k => if found.isSome && k + 1 == row then value.toRat else before
      check rows path "CUDLFSN" text (← d.values path name c 0 layers) want fun k => if k + 1 == row then e else 0
    let (k, a, b, e) := found.getD (0, 0, 0, 0)
    let (s, mass) := (cp * a + dec (gh[k - 1]!), m.float)
    -- The adjustment changes its errors little; `e` is a difference of humidities.
    let (ea, eb) := (20 * u * a.float + 400 * u, 200 * u * b.float)
    compare "td" "temperature" (-1) k a ea
    compare "qd" "humidity" (-1 / 1024) k b eb
    compare "mfd" "mass flux" 0 k (-m) (2 * u * mass)
    compare "mfds" "flux of dry static energy" 0 k (-(m * s)) (mass * (cp.float * ea + 6 * u * s.float))
    compare "mfdq" "flux of vapour" 0 k (-(m * b)) (mass * (eb + 4 * u * b.float))
    -- Air that is saturated already takes up exactly nothing.
    let eTaken := if e ≤ 0 then 0 else mass * (eb + 4 * u * e.float)
    compare "dmfdp" "evaporation" 0 (k - 1) (-(m * e / 2)) eTaken
    check rows path "CUDLFSN" "precipitation left" (← d.values path "rain" c 0 1) #[(rain - m * e / 2).toRat]
      fun _ => if found.isSome then eTaken + u * rain.float else 0
  IO.println s!"A downdraught starts in {started} of 40 columns, in {later} of them not at the first level that is \
    looked at. At {light} levels the mixture is not heavier than the air around it, and at {dry} there is too little \
    precipitation.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

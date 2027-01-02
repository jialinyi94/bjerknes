import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the updraughts of the mixed layer in OpenIFS with their definition

Usage: `lake env lean --run turbulence/Updraught.lean FILE.out...`, for files written by `updraught.F90`.

The formulas of `MixedLayerUpdraught.lean` are repeated with 200 binary digits after the point. Nothing proves that this
is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- One third as the program writes it. -/
def third : ℚ := 33333 / 100000

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let c ← d.values path "const" 0 0 13
  let x := c.map exact
  let (g, Rd, cp, r, κ, least) := (x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!)
  let (Lv, Ls, freezing) := (x[6]!, x[7]!, x[8]!)
  -- Levels have the numbers of the program. Level `k` is above layer `k`, and the arrays start at 0.
  let (level₉, level₅, level₇) := (c[9]!.num.toNat, c[10]!.num.toNat, c[11]!.num.toNat)
  let threshold := x[12]!
  let mut kinds : Array ℕ := #[0, 0, 0, 0]
  let mut (carrying, limited, lowest, capped, thin, thick) := (0, 0, 0, 0, 0, 0)
  for i in List.range 160 do
    let col := i + 1
    let run := (← d.values path "step" (i / 40) 0 2).map exact
    let (dt, deepest) := (run[0]!, run[1]!)
    let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
    let one (name : String) := return exact (← d.values path name col 0 1)[0]!
    let int (name : String) := return (← d.values path name col 0 1)[0]!.num.toNat
    let test (text name : String) (w : Array Approx) (limit : Float := 1e-10) : IO Unit := do
      check rows path "VDFHGHTN" text (← d.values path name col 0 w.size) (w.map (·.val.toRat))
        (fun k => 2 * w[k]!.err) limit
    let (t, q, u, v, φ, p) := (← get "t", ← get "q", ← get "um", ← get "vm", ← get "geo", ← get "p")
    let (s, s') := (← get "cptgz", ← get "slgs")
    let (φh, ph) := (← get "geoh" (layers + 1), ← get "ph" (layers + 1))
    -- The parcel.
    let (tu, qu, lu, speed) := (← get "tu", ← get "qu", ← get "lu", ← get "speed")
    -- Without cloud the program has -1 here, which becomes 0.
    let (base, top) := (← int "cbot", ← int "ctop")
    let bottom := layers - 1
    let J := (← one "khfl") + r * t[bottom]! * (← one "kqfl")
    test "flux of buoyancy from the ground" "khvfl" #[J]
    -- The Richardson number between a layer and the next one.
    let R (k : ℕ) : Approx := if k == bottom then 0 else
      (φ[k]! - φ[k + 1]!) * (2 * (s[k]! - s[k + 1]!) / (s[k]! + s[k + 1]! - φ[k]! - φ[k + 1]!)
          + r * (q[k]! - q[k + 1]!))
        / max least ((u[k]! - u[k + 1]!) * (u[k]! - u[k + 1]!) + (v[k]! - v[k + 1]!) * (v[k]! - v[k + 1]!))
    let Rs := (Array.range layers).map R
    test "Richardson number" "ri" Rs
    let inversion := max (s'[level₇ - 1]! - s'[level₉ - 1]!) (s'[level₉ - 1]! - s'[bottom]!) * (1 / cp)
    test "strength of the inversion" "eis" #[inversion]
    -- The static energy and the water of the parcel, with its cloud as vapour. All cloud is ice below 0 °C.
    let heat := (Array.range layers).map fun k =>
      cp * tu[k]! + φh[k]! - (if freezing ≤ tu[k]! then Lv else Ls) * lu[k]!
    test "static energy of the updraughts" "slu" (heat.push heat[bottom]!)
    let total := (Array.range layers).map fun k => qu[k]! + lu[k]!
    test "water of the updraughts" "qtu" (total.push total[bottom]!)
    -- The top, the kind of boundary layer and the two heights.
    let unstable := J < 0
    let rises (k : ℕ) : Bool := decide (unstable ∧ (0 : Approx) < speed[k - 1]! ∧ Rs[k - 1]! < (50 : Approx))
    let highest := ((List.range' 2 (layers - 1)).find? rises).getD layers
    let cloudTop := if base == top then base else top + 1
    let sheet := unstable ∧ 0 < base ∧ threshold < inversion ∧ ph[base - 1]! - ph[cloudTop - 1]! ≤ deepest
    let kind : ℕ := if ¬ unstable then 0 else if base = 0 then 1 else if sheet then 2 else 3
    let last := if sheet then cloudTop else highest
    let height (k : ℕ) := min (φh[level₅ - 1]! * (1 / g)) (φh[k - 1]! * (1 / g))
    let zero : Approx := 0
    test "kind of boundary layer" "kind" #[exact kind]
    test "level of the top" "kinv" #[exact (Nat.max level₅ last : ℕ)]
    test "height of the top" "zinv" #[if unstable then height last else zero]
    test "height of the cloud base" "zbase" #[if unstable ∧ 0 < base then φh[base - 1]! * (1 / g) else -100]
    test "level of the cloud base" "kbase" #[← one "cbot"]
    test "level of the cloud top" "ktop" #[← one "ctop"]
    kinds := kinds.modify kind (· + 1)
    if unstable ∧ last < level₅ then capped := capped + 1
    if unstable ∧ 0 < base ∧ base == top then thin := thin + 1
    if unstable ∧ 0 < base ∧ threshold < inversion ∧ ¬ sheet then thick := thick + 1
    -- The mass flux. Only air without cloud has one.
    let zi := if ¬ unstable then zero else if 0 < base then height base else height last
    let z := φh[bottom]! * (1 / g)
    let limit (k : ℕ) := (p[k]! - p[k - 1]!) * (3 / (g * dt))
    let active := z < zi ∧ kind ≤ 1
    let density := p[bottom]! / (Rd * t[bottom]! * (1 + r * q[bottom]!))
    let first := lit (1 / 10) * lit (12 / 10) * anyPower (exact (3 / 2) * κ * max 0 (-J) * g * z / t[bottom]!) third
      * sqrt (1 - z / zi) * density
    let start := if active then min first (limit bottom) else 0
    let free (k : ℕ) := start * φh[k]! / φh[bottom]! * ((1 - φh[k]! * (1 / g) / zi) * (1 - φh[k]! * (1 / g) / zi))
    let inside (k : ℕ) : Bool := decide (active ∧ φh[k]! * (1 / g) < zi)
    let flux := (Array.range (layers + 1)).map fun k =>
      if k == layers then 0 else if k == bottom then start else if inside k then min (free k) (limit k) else 0
    test "mass flux" "mf" flux 1e-8
    if active then carrying := carrying + 1
    if active ∧ limit bottom < first then lowest := lowest + 1
    if (List.range bottom).any fun k => inside k ∧ decide (limit k < free k) then limited := limited + 1
    -- The wind, from the ground up.
    for (name, text, around, given) in [("wu", "`U`", u, ← get "uu"), ("wv", "`V`", v, ← get "vu")] do
      let mut w : Array Approx := given.push around[bottom]!
      for k in (List.range bottom).reverse do
        if inside k then
          let change := flux[k]! - flux[k + 1]!
          let share := (if 0 ≤ change then lit (9 / 10) else lit (1 / 10) * exact (1 / 2))
            * max (change / (flux[k]! + lit 1e-10)) (-(change / (flux[k]! + lit 1e-10)))
          w := w.set! k ((w[k + 1]! * (1 - share) + 2 * share * around[k]!) / (1 + share))
      test s!"wind in the updraughts, {text}" name w 1e-8
  IO.println s!"{kinds[0]!} columns are stable at the ground, {kinds[1]!} have no cloud, {kinds[2]!} a sheet of \
    stratocumulus and {kinds[3]!} cumulus.\n\n{carrying} columns have updraughts here. In {limited} the limit acts, \
    and in {lowest} already at the lowest level. In {capped} columns the top is higher than the program allows. In {thin} \
    the cloud has one level only. \
    In {thick} the inversion is strong enough for stratocumulus \
    and the cloud too thick.\n"
  for (mixing, text) in [(1, "with the mixing of VDFEXCU"), (0, "without mixing")] do
    let w ← d.values path "water" mixing 0 6
    IO.println s!"Of {w[0]!} more columns, {text}, {w[1]!} have negative water at the end of the longer step and \
      {w[2]!} after the step. The least part of its water that a layer keeps is {toFloat w[3]!}. In {w[4]!} of the \
      columns with negative water this is the lowest layer, and in {w[5]!} the ground gives no water.\n"
  IO.println s!"In {(← d.values path "water" 1 6 1)[0]!} of them the limit acts. In \
    {(← d.values path "water" 0 6 1)[0]!} the updraughts take from no layer more than it has.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

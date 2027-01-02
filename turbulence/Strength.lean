import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the strength of turbulent mixing in OpenIFS with its definition

Usage: `lake env lean --run turbulence/Strength.lean FILE.out...`, for files written by `strength.F90`.

The formulas of `MixingStrength.lean` and `BoundaryLayerHeight.lean` are repeated with 200 binary digits after the
point. Nothing proves that this is correct. The estimates of the rounding errors are those of `RunningError.lean`. They
are not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- One third as the program stores it, in double precision. -/
def third : ℚ := 6004799503160661 / 2 ^ 54

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let x := (← d.values path "const" 0 0 10).map exact
  let (g, Rd, cp, r, Lv, κ) := (x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!)
  let (least, Λ, tiny, slowest) := (x[6]!, x[7]!, (100 : Approx) * x[8]!, x[9]!)
  let mut (searched, found, near) := (0, 0, 0)
  let mut (stable, unstable, mixedLayers, clouds, cumulus, tops, limited, calm, high) := (0, 0, 0, 0, 0, 0, 0, 0, 0)
  for i in List.range 160 do
    let col := i + 1
    let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
    let one (name : String) := return exact (← d.values path name col 0 1)[0]!
    let int (name : String) := return (← d.values path name col 0 1)[0]!.num.toNat
    let test (text name : String) (w : Array Approx) : IO Unit := do
      check rows path "VDFEXCU" text (← d.values path name col 0 w.size) (w.map (·.val.toRat))
        (fun k => 2 * w[k]!.err) (limit := 1e-10)
    let (u, v, t, q, φ) := (← get "um", ← get "vm", ← get "t", ← get "q", ← get "geo")
    -- `φh[k]` and `p[k]` are the values above layer `k`, as in the program `PGEOH(JL,JK)` with `JK = k`.
    let (φh, p) := (← get "geoh" (layers + 1), ← get "ph" (layers + 1))
    let (ri, lw, sw, s) := (← get "ri", ← get "lw", ← get "sw", ← get "cptgz")
    let (z₀, heat, water, w) := (← one "z0", ← one "khfl", ← one "kqfl", ← one "khvfl")
    let us := max (sqrt (← one "kmfl")) slowest
    let (top, base, cloudTop, kind) := (← int "kinv", ← int "kbase", ← int "ktop", ← int "kind")
    -- `IINV`, a level. The layers above and below level `k` are `k - 1` and `k`, counted from 0.
    let inv := top - 1
    let bottom := layers - 1
    -- The height of the boundary layer in stable air.
    let static (k : ℕ) := cp * t[k]! * (1 + r * q[k]!) + φ[k]!
    let mut (below, height) := ((0 : Approx), (none : Option Approx))
    if 0 < w then
      for k in (List.range bottom).reverse do
        if height.isNone then
          let R := (φ[k]! - φ[bottom]!) * ((static k - (static bottom + lit 1e-10)) / (static k - φ[k]!))
            / max least (u[k]! * u[k]! + v[k]! * v[k]!)
          if exact (1 / 4) < R then
            height := some (((R - exact (1 / 4)) * φ[k + 1]! + (exact (1 / 4) - below) * φ[k]!) / ((R - below) * g))
          else below := R
    if 0 < w then searched := searched + 1
    if height.isSome then found := found + 1
    let h := height.getD 0
    let radiation (k : ℕ) := lw[k - 1]! + sw[k - 1]!
    let cooling := if kind == 2 then
      max (-(min (radiation inv) (radiation (inv - 1))) * (φh[inv - 1]! - φh[inv]!) * (1 / g)) 0 else 0
    let mut (heats, winds, heatsK, windsK) := (#[], #[], #[], #[])
    for level in List.range' 1 bottom do
      -- Layers above and below.
      let (a, b) := (level - 1, level)
      let dφ := φ[a]! - φ[b]!
      let (du, dv) := (u[a]! - u[b]!, v[a]! - v[b]!)
      let R := ri[a]!
      let shear := sqrt (max least (du * du + dv * dv)) / dφ * g
      if du * du + dv * dv < least then calm := calm + 1
      let z := exact (1 / 2) * (1 / g) * (φ[a]! + φ[b]!) + z₀
      let length (l : Approx) := κ * z * l / (κ * z + l)
      let mut (kH, kM) := ((0 : Approx), (0 : Approx))
      if 0 < R then
        stable := stable + 1
        let inside := φ[a]! * (1 / g) ≤ h
        if inside ∧ 300 < lit 0.1 * h then high := high + 1
        let l := length (if inside then min 300 (max 30 (lit 0.1 * h)) else 30)
        let root := sqrt (1 + R)
        kM := shear * (l * l) * (1 / (1 + 10 * R / root))
        kH := shear * (l * l) * (1 / (1 + 10 * R * root))
      else
        unstable := unstable + 1
        let l := length Λ
        let (φM, φH) := (1 / sqrt (sqrt (1 - 16 * R)), 1 / sqrt (1 - 16 * R))
        kM := shear * (l * l) * (1 / (φM * φM))
        kH := shear * (l * l) * (1 / (φM * φH))
      if inv < level ∧ inv < bottom then
        mixedLayers := mixedLayers + 1
        let z := φh[level]! * (1 / g)
        let L := if w < 0 then
          -(max tiny (-(us * us * us * t[bottom]! / (κ * g * (w - lit 1e-10))))) else 1
        let share := z / max tiny (φh[inv]! * (1 / g))
        let rest := 1 - share
        let mut shape := z * (rest * rest)
        if 2 ≤ kind ∧ cloudTop + 1 < base ∧ cp * heat < lit (-0.1) ∧ -cp * heat < exact (-1 / 4) * Lv * water then
          cumulus := cumulus + 1
          let low := 1 - min 1 (z / max tiny (φh[base - 1]! * (1 / g)))
          shape := z * (rest * rest * rest * rest) + z * (low * low)
        kH := κ / anyPower (1 - 39 * (z / L)) (-third) * us * shape
        kM := κ / anyPower (1 - 15 * (z / L)) (-third) * us * shape
        if kind == 2 then
          let depth := φh[inv]! * (1 / g)
          let speed := if 0 < cooling then anyPower (g / t[a]! * depth * cooling) third else 0
          if 0 < cooling then clouds := clouds + 1
          let part := lit 0.85 * κ * speed * (z * z) / depth * sqrt (1 - z / depth)
          kH := kH + part
          kM := kM + part
      if level == inv ∧ inv < bottom then
        let flux := max 0 (-(lit 0.2) * w + (if kind == 2 then lit 0.2 * cooling else 0))
        let jump := (s[a - 1]! - s[a]!) * (1 / cp) + r * exact (1 / 2) * (q[a - 1]! - q[a]!) * (t[a]! + t[a - 1]!)
        let k := if lit 1e-3 < jump then flux * (φ[a - 1]! - φ[a]!) * (1 / g) / jump else 0
        if 0 < k then tops := tops + 1
        if 0 < jump ∧ jump < lit 2e-3 then near := near + 1
        kH := k
        kM := k
      if 1000000 < kH ∨ 1000000 < kM then limited := limited + 1
      kH := min kH 1000000
      kM := min kM 1000000
      let scale := g * p[level]!
        / (exact (1 / 2) * Rd * dφ * (t[a]! * (1 + r * q[a]!) + t[b]! * (1 + r * q[b]!)))
      heatsK := heatsK.push kH
      windsK := windsK.push kM
      heats := heats.push (kH * scale)
      winds := winds.push (kM * scale)
    test "diffusivity for heat" "kh" heatsK
    test "diffusivity for the wind" "km" windsK
    test "coefficient for heat, `PCFH`" "cfh" heats
    test "coefficient for the wind, `PCFM`" "cfm" winds
  IO.println s!"The search for the height runs in {searched} columns and finds it in {found}. At {near} tops the jump \
    is between 0 and 0.002 K."
  IO.println s!"Levels: {stable} with stable and {unstable} with unstable or neutral air; of these {mixedLayers} in a \
    mixed layer, {clouds} with cooling at the top of a cloud, {cumulus} with the shape for a cloud base, and {tops} at \
    the top of a mixed layer with mixing. The limit acts at {limited} levels, the least shear at {calm}, and the \
    longest mixing length for stable air at {high}.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

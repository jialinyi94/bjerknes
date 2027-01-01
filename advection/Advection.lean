import Bjerknes.Advection.Update
import Bjerknes.Numeric.Comparison

/-!
# Compare the interpolation routines of OpenIFS with the definitions

Usage: `lake env lean --run advection/Advection.lean FILE.out...`, for files written by `driver.F90`.

This program evaluates the definitions in `Bjerknes/Advection` on rational numbers, without rounding, from the
positions, the grid and the fields that the Fortran read. This includes the search for the row, the points and the
levels around each departure point, with 30 digits of `π`, and the weights that `stencilAt` chooses. The power for each
arrival level is set here. The strength of the filter contains an exponential function, so it is computed
here to 40 digits instead of with `levelStrength`.

The estimates add up the rounding errors that we expect in double precision. They are not proved.
-/

open Bjerknes.Advection Bjerknes.Numeric

/-- `exp (-y)` for `y ≥ 0`, from the series of `exp (-y / 1024)`, cut to 200 binary digits at each step. -/
def expNeg (y : ℚ) : ℚ := Id.run do
  let cut (q : ℚ) : ℚ := (q * 2 ^ 200).floor / 2 ^ 200
  let z := -y / 1024
  let mut term : ℚ := 1
  let mut sum : ℚ := 1
  for i in [1:60] do
    term := cut (term * z / i)
    sum := sum + term
  for _ in [0:10] do sum := cut (sum * sum)
  return sum

/-- `filterStrength` of `VerticalWeights.lean`, for pressures of at least 1 Pa. -/
def strength (p : ℚ) : ℚ := 5 / 1000 * (1 / 10 + (1 - 1 / 10) * 1 / (1 + expNeg ((p - 1) / 300) * 10000))

/-- To 30 digits. -/
def π : ℚ := 3141592653589793238462643383280 / 10 ^ 30

def abs' (x : ℚ) : Float := (toFloat x).abs
def maxAbs (a : Array ℚ) : Float := a.foldl (fun m x => max m (abs' x)) 0
/-- The sum of the absolute values of the four weights. -/
def size (w : Fin 3 → ℚ) : Float := abs' (w 0) + abs' (w 1) + abs' (w 2) + abs' (1 - w 0 - w 1 - w 2)

/-- Results for all points, with their estimates. -/
structure Column where
  want : Array ℚ := #[]
  estimate : Array Float := #[]

def Column.push (c : Column) (x : ℚ) (e : Float) : Column := ⟨c.want.push x, c.estimate.push e⟩

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let fail {β : Type} (m : String) : IO β := throw (.userError s!"{path}: {m}")
  let d ← readData path
  let nat (q : ℚ) : ℕ := q.num.toNat
  let sizes ← d.values path "sizes" 0 0 5
  let n := nat sizes[0]!
  let np := nat sizes[1]!
  let special := nat sizes[2]!
  let nb := nat sizes[3]!
  let lat ← d.values path "lat" 0 0 14
  let density ← d.values path "density" 0 0 14
  let start ← d.values path "start" 0 0 14
  let eta ← d.values path "eta" 0 0 (n + 2)
  let half ← d.values path "half" 0 0 (n + 1)
  let bHalf ← d.values path "b_half" 0 0 (n + 1)
  let standard ← d.values path "standard" 0 1 n
  let mut t := #[]
  let mut q := #[]
  for k in [0:n + 2] do
    t := t.push (← d.values path "t" k 1 nb)
    q := q.push (← d.values path "q" k 1 nb)
  let m := np * n
  let lon ← d.values path "lon" 0 0 m
  let latitude ← d.values path "latitude" 0 0 m
  let level ← d.values path "level" 0 0 m
  -- The number of levels of constant pressure at the top, as the program counts them.
  let flat (k : ℕ) : ℕ := if ((Array.range (k + 1)).all fun i => bHalf[i]! == 0) then 1 else 0
  let strengths := (Array.range n).map fun i => strength standard[i]! * ((flat i + flat (i + 1) : ℕ) : ℚ)

  -- The table of `SUVSLETA` for the search in the vertical.
  let steps := tableSize ((Array.range n).foldl (fun m i => min m (half[i + 1]! - half[i]!)) 1)
  unless steps = nat sizes[4]! do fail "size of the table"
  let c := (eta[n + 1]! - eta[0]!) / steps
  -- This is `levelTable`, with the earlier entries kept.
  let mut table := #[advance c (eta[·]!) n 0 1]
  for j in [1:steps + 1] do table := table.push (advance c (eta[·]!) n j table[j - 1]!)
  check rows path "SUVSLETA" "table of levels" (← d.values path "table" 0 0 (steps + 1)) (table.map fun k : ℕ => (k : ℚ))
    (fun _ => 0)
  let scale : ℚ := (4 * 8 + 2) / (4 * π)

  let mut out : Std.HashMap (String × ℕ) Column := {}
  let mut order : Array (String × String × String × ℕ) := #[]
  for c in [("LASCAW", "level", "klev", 1), ("LASCAW", "choice near the boundaries", "noweno", 1),
      ("LASCAW", "index of the first point", "l0", 4), ("LASCAW", "the same at the arrival level", "lh0", 4),
      ("LASCAW", "distance in latitude", "dlat", 1), ("LASCAW", "distance in longitude", "dlo", 4),
      ("LASCAW", "distance in the vertical", "dver", 1), ("SUHSLMER, LASCAW_CLA", "weights in latitude", "cla", 3),
      ("LASCAW_CLO", "weights in longitude", "clo1", 3), ("LASCAW_CLO", "weights in longitude", "clo2", 3),
      ("SUVSLETA, LASCAW_VINTW", "vertical weights", "vintw", 9),
      ("SUVSLETA, LASCAW_VINTW", "filtered weights", "vintwslvf", 9),
      ("SUVSLETA, LASCAW", "weights of the three parts", "cw", 3), ("LAITLI", "temperature", "laitli", 1),
      ("LAITRI", "temperature, 3 limiters", "laitri", 3), ("LAIDDI", "temperature, 2 limiters", "laiddi", 2),
      ("LAITRIQM3D", "mixing ratio", "laitriqm3d", 1), ("LAMINMAXINT", "smallest value", "innermin", 1),
      ("LAMINMAXINT", "largest value", "innermax", 1), ("LAITRI_WENO", "temperature", "weno_t", 1),
      ("LAITRI_WENO", "mixing ratio", "weno_q", 1)] do
    for i in [0:c.2.2.2] do
      order := order.push (c.1, c.2.1, c.2.2.1, i)
      out := out.insert (c.2.2.1, i) {}
  let put (out : Std.HashMap (String × ℕ) Column) (name : String) (i : ℕ) (x : ℚ) (e : Float) :=
    out.modify (name, i) (·.push x e)

  for s in [0:m] do
    let θ := latitude[s]!
    let l := lon[s]!
    let η := level[s]!
    let arrival := s / np + 1
    -- The arrays start with row -2.
    let first := (rowBefore scale (π / 2) (fun j => lat[(j + 2).toNat]!) θ + 1).toNat
    let above := levelBefore c (eta[·]!) n (table[·]!) η
    let index := fun j : Fin 4 => (column density[first + j]! l).toNat
    let la := fun j : Fin 4 => lat[first + j]!
    let etaQ := fun k => eta[k]!
    -- The power is two in the uppermost arrival levels.
    let st := stencilAt n etaQ (fun b => strengths[b - 1]!) (if arrival ≤ special then 2 else 0) la
      (fun j => (index j : ℚ) / density[first + j]!) (fun j => 1 / density[first + j]!) θ l η above
    let w := st.w
    let lev := st.level
    let pos := fun j : Fin 4 => nat start[first + j]! + index j + 1
    -- Four by four points on a level, as tables.
    let plane (f : Array (Array ℚ)) (k : ℕ) : Fin 4 → Fin 4 → ℚ :=
      let a := (Array.range 16).map fun i => (f[k]!)[nat start[first + i / 4]! + index (Fin.ofNat 4 (i / 4)) + i % 4]!
      fun j i => a[4 * j.val + i.val]!
    let noweno : ℤ := (lowerStart n above - lev - 1 : ℤ) + (upperStart above - lev + 1)
    out := put out "klev" 0 lev 0
    out := put out "noweno" 0 noweno 0
    let zlo := fun j : Fin 4 => abs' (l * density[first + j]!)
    for j in [0, 1, 2, 3] do
      let j' := Fin.ofNat 4 j
      out := put out "l0" j (pos j' + nb * lev : ℕ) 0
      out := put out "lh0" j (pos j' + nb * arrival : ℕ) 0
      out := put out "dlo" j (w.dlon j') (2 * u * zlo j')
    out := put out "dlat" 0 w.dlat (4 * u)
    out := put out "dver" 0 st.dver (4 * u)
    let z := max (zlo 1) (zlo 2)
    for i in [0, 1, 2] do
      let i' := Fin.ofNat 3 i
      out := put out "cla" i (w.clat i') (16 * u * abs' (w.clat i'))
      out := put out "clo1" i (w.clon 1 i') ((6 + 4 * zlo 1) * u)
      out := put out "clo2" i (w.clon 2 i') ((6 + 4 * zlo 2) * u)
    -- The three sets of vertical weights: central, lower, upper. Tables, so that each is computed once.
    let table₃ := fun v : Fin 3 → Fin 3 → ℚ => (#[0, 1, 2].map fun k => #[v k 0, v k 1, v k 2] : Array (Array ℚ))
    let plain := table₃ st.plain
    let filtered := table₃ st.filtered
    for k in [0, 1, 2] do
      for i in [0, 1, 2] do
        out := put out "vintw" (3 * k + i) (plain[k]!)[i]! (16 * u * (1 + maxAbs plain[k]!))
        out := put out "vintwslvf" (3 * k + i) (filtered[k]!)[i]! (24 * u * (1 + maxAbs filtered[k]!))
    -- Near the boundaries `LASCAW` does not set the weights of the parts. The driver has set them to zero.
    let c := if st.six then #[st.parts 0, st.parts 1, st.parts 2] else #[0, 0, 0]
    let x := fun i => eta[lev - 1 + i]!
    let loss := if st.six then 1 / abs' (1 - (x 1 - x 4) * (x 1 - x 5) / ((x 0 - x 4) * (x 0 - x 5))) else 0
    for i in [0, 1, 2] do out := put out "cw" i c[i]! ((20 + 10 * loss) * u * abs' c[i]!)
    let st := { st with
      plain := fun k i => (plain[k.val]!)[i.val]!, filtered := fun k i => (filtered[k.val]!)[i.val]!,
      parts := fun k => c[k.val]! }

    -- The interpolations. `horizontalError` bounds the error on one level for values up to 1.
    let horizontalError := (100 + 20 * z) * u * size w.clat
    let run (f : Array (Array ℚ)) (big : Float) := Id.run do
      let p := fun k : Fin 4 => plane f (lev + k)
      let e := horizontalError * big
      return (p, (e + 40 * u * big) * size (st.plain 0))
    let (p, e) := run t 300
    let v := st.plain 0
    out := put out "laitli" 0 (st.slow (plane t)) e
    out := put out "laitri" 0 (full unlimited unlimited w v p) e
    out := put out "laitri" 1 (st.wind (plane t)) e
    out := put out "laitri" 2 (full limit limit w v p) e
    let here := plane t arrival
    out := put out "laiddi" 0 (horizontal unlimited w here) (horizontalError * 300)
    out := put out "laiddi" 1 (st.surface here) (horizontalError * 300)
    let (p, e) := run q 0.02
    out := put out "laitriqm3d" 0 (st.condensate (plane q)) e
    out := put out "innermin" 0 (innerMin p) 0
    out := put out "innermax" 0 (innerMax p) 0
    -- `LAITRI_WENO`.
    let low : ℚ := 100 / 2 ^ 52
    for (name, f, big, vs, value) in [("weno_t", t, (300 : Float), st.filtered, st.temperature low (plane t)),
        ("weno_q", q, 0.02, st.plain, st.vapour low (plane q))] do
      let e := horizontalError * big
      if st.six then
        let p := fun k : Fin 6 => plane f (lev - 1 + k)
        -- The values on the six levels, for the estimate.
        let zs := #[bilinear w (p 0), horizontal unlimited w (p 1), horizontal limit w (p 2), horizontal limit w (p 3),
          horizontal unlimited w (p 4), bilinear w (p 5)]
        let zf := fun i : Fin 6 => zs[i.val]!
        let parts := #[0, 1, 2].map fun k : Fin 3 => toFloat (weightedValue (vs k) (part k zf))
        let spread := (parts.foldl max parts[0]!) - (parts.foldl min parts[0]!)
        let steepest := (zs.map toFloat).foldl max (-1e300) - (zs.map toFloat).foldl min 1e300
        let relative := (#[0, 1, 2].map fun k : Fin 3 =>
          (60 * steepest * e + 100 * big * big * u) / (toFloat (roughness (part k zf)) + 1e-6)).foldl max 0
        let sizes := (#[0, 1, 2].map fun k : Fin 3 => size (vs k)).foldl max 0
        out := put out name 0 value ((e + 60 * u * big) * sizes
          + spread * ((40 + 10 * loss) * u + st.power.toFloat * 2 * relative))
      else
        out := put out name 0 value ((e + 60 * u * big) * size (vs 0))

  for (routine, quantity, name, i) in order do
    let got ← d.values path name i 0 m
    let some c := out[(name, i)]? | fail "missing column"
    -- With power two the weights react strongly to rounding errors where the values vary little.
    check rows path routine quantity got c.want (fun k => c.estimate[k]!)
      (limit := if routine == "LAITRI_WENO" then 1e-9 else 1e-11)
  -- The branch of `LASCAW` for the trajectory gives the same numbers.
  for (routine, quantity, name, i) in order do
    if ["klev", "l0", "dlat", "dlo", "dver"].contains name then
      let some c := out[(name, i)]? | fail "missing column"
      check rows path routine (quantity ++ ", trajectory") (← d.values path (name ++ "_101") i 0 m) c.want
        (fun k => c.estimate[k]!)

def main : List String → IO UInt32 := compareAll compareFile

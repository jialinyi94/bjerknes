import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the strength of the convection in OpenIFS with its definition

Usage: `lake env lean --run convection/Closure.lean FILE.out...`, for files written by `closure.F90`.

The formulas of `ConvectiveClosure.lean` are repeated with 200 binary digits after the point. Nothing proves that this
is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are not proved.

What the routines called by `CUMASTRN` return is taken from the Fortran as exact. The program computes what
`CUMASTRN` does with it, up to the call of `CUFLXN`.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- The constants of the driver, with the time step and the depth of deep convection of a run. -/
structure Constants where
  (cp r Lv g a π dt depth : Approx)
  /-- The levels near 60, 950 and 500 hPa. -/
  (high low middle : ℕ)

/-- A column. Level `k` is at index `k`, and index 0 is not used. -/
structure Column where
  (t q qs p geo ph gh th qh u v ω dT dq dTa dqa : Array Approx)
  (area heat moisture : Approx)
  land : Bool

/-- What `CUBASEN` returns. -/
structure Base where
  found : Bool
  (base top departure : ℕ)
  (T Q L : Array Approx)

/-- What `CUASCN`, `CUDLFSN` and `CUDDRAFN` return. The fluxes of the updraught are `up`, with the mass flux first, and
those of the downdraught `down`. -/
structure Draughts where
  (found sinks : Bool)
  (type base top start : ℕ)
  (M w : Approx)
  (T Q L Td Qd : Array Approx)
  (up down : Array (Array Approx))

/-- The mass fluxes. -/
def Draughts.Mu (b : Draughts) : Array Approx := b.up[0]!
def Draughts.Md (b : Draughts) : Array Approx := b.down[0]!

structure Counts where
  (deep shallow middle sinking moist fast weak strong least most night land sea lowest base above changed stop : ℕ := 0)

section

variable (c : Constants) (a : Column)

def thickness (k : ℕ) : Approx := a.ph[k + 1]! - a.ph[k]!

/-- The largest mass flux at level `k`. -/
def most (k : ℕ) : Approx := (a.ph[k]! - a.ph[k - 1]!) * (3 / (c.g * c.dt))

def total (first last : ℕ) (f : ℕ → Approx) : Approx :=
  (List.range' first (last + 1 - first)).foldl (fun s k => s + f k) 0

/-- What the tendencies add below the cloud base: moist static energy, and virtual temperature. -/
def supply (base : ℕ) : Approx × Approx :=
  let first := Nat.max c.high base
  (total first layers fun k => (c.Lv * a.dq[k]! + c.cp * a.dT[k]!) * thickness a k,
    total first layers fun k => (a.dT[k]! + c.r * a.t[k]! * a.dq[k]!) * thickness a k)

/-- The first guess of the mass flux, with the type and whether there is a cloud base. -/
def firstGuess (b : Base) : Approx × ℕ × Bool :=
  if !b.found then (0, 0, false) else
  let k := b.base
  if c.depth ≤ a.ph[k]! - a.ph[b.top]! then (most c a k * lit 0.1, 1, true) else
  let D := (supply c a k).1
  if 0 < D then
    let h := c.cp * (b.T[k]! - a.th[k]!) + c.Lv * (b.Q[k]! + b.L[k]! - a.qh[k]!)
    let least := max (lit 0.01 * a.qh[k]!) (lit 1e-10)
    (min (D / (c.g * max h (100000 * least))) (most c a k), 2, true)
  else (most c a k * lit 0.1, 2, false)

/-- The mass flux of deep convection. -/
def deep (departure : ℕ) (b : Draughts) : Approx × Counts := Id.run do
  let mut n : Counts := { deep := 1 }
  let (base, top, last) := (b.base, b.top, layers)
  let dx := max (2 * c.a * sqrt (c.π * a.area)) 100
  let factor :=
    if dx < 8000 then let y := -log (dx / 8000); 1 + y * y
    else let y := 1 + lit 1.6 * dx / 125000; if 125000 < dx then min 3 y else y
  let inside (f : ℕ → Approx) := total (Nat.max c.high (top + 1)) base f
  let heat := inside fun k => max 0 (((a.t[k - 1]! - a.t[k]! + (a.geo[k - 1]! - a.geo[k]!) * (1 / c.cp)) / a.th[k]!
    + c.r * (a.q[k - 1]! - a.q[k]!)) * (c.g * (b.Mu[k]! + b.Md[k]!)))
  let cape (T q : ℕ → Approx) := inside fun k =>
    ((b.T[k]! - T k) / T k + c.r * (b.Q[k]! - q k) - b.L[k]!) * (a.p[k]! - a.p[k - 1]!)
  let C := cape (a.th[·]!) (a.qh[·]!)
  -- The same without what the wind has brought in this step.
  let before (x y : Array Approx) (k : ℕ) := x[k]! - exact (1 / 2) * (y[k]! + y[k - 1]!) * c.dt
  let C' := lit 0.8 * cape (before a.th a.dTa) (before a.qh a.dqa) + (1 - lit 0.8) * C
  let τ := (a.gh[top]! - a.gh[base]!) / ((2 + min 15 b.w) * c.g) * factor
  let brought := total c.high last (fun k => a.dqa[k]! * thickness a k * (a.q[k]! / a.qs[k]!)) * c.Lv / a.gh[top]! * τ
    / max (exact 1.25) factor * lit 0.8
  let moist := total (Nat.max c.high top) last (fun k => a.q[k]! / a.qs[k]! * thickness a k)
    / (a.ph[last + 1]! - a.ph[top]!)
  let mut below : Approx := 0
  if a.ph[last + 1]! - a.ph[departure]! < 5000 then
    let warmer := (supply c a base).2
    if a.land then
      below := warmer * τ / factor
      n := { n with land := 1 }
    else
      let square (x : Approx) := x * x
      let wind := 2 + sqrt (exact (1 / 2) * (square a.u[base]! + square a.v[base]! + square a.u[c.low]!
        + square a.v[c.low]!))
      below := warmer * (min 10000 (a.gh[base]! - a.gh[last + 1]!) / (c.g * wind))
      n := { n with sea := 1 }
  below := max below (-2 * C')
  let x := if moist ≤ lit 0.94 || a.ω[c.middle]! < -100 then C' - below + brought else C - below
  if ¬ moist ≤ lit 0.94 then n := { n with moist := 1 }
  if ¬ moist ≤ lit 0.94 && a.ω[c.middle]! < -100 then n := { n with fast := 1 }
  if x < lit 0.05 * C then n := { n with weak := 1 }
  if 5000 < x then n := { n with strong := 1 }
  if τ < 720 then n := { n with least := 1 }
  if 10800 < τ then n := { n with most := 1 }
  let taken := min (max (lit 0.05 * C) x) 5000
  let M := max (taken * b.M / (max (lit 1e-4) heat * max 720 (min 10800 τ))) (lit 0.001)
  if M ≤ lit 0.001 then n := { n with lowest := 1 }
  return (min M (most c a base), n)

/-- The mass flux of shallow and mid-level convection. -/
def other (b : Draughts) : Approx × Counts :=
  let k := b.base
  let Md := b.Md[k]!
  let ε := if Md < 0 then -Md / max b.M (lit 1e-10) else 0
  if b.type == 2 then
    let D := (supply c a k).1
    if ¬ 0 < D then (min b.M (most c a k), { shallow := 1 }) else
    let moisture := b.Q[k]! + b.L[k]! - ε * b.Qd[k]! - (1 - ε) * a.qh[k]!
    let excess (i : ℕ) := c.cp * (b.T[i]! - ε * b.Td[i]! - (1 - ε) * a.th[i]!) + c.Lv * moisture
    let h := c.g * max (exact (1 / 2) * (excess k + excess (k - 1))) (lit 0.1 * c.cp)
    let M := D / h
    if lit 0.9 * most c a k / 3 < M && h < exact (1 / 2) * c.g * c.cp then
      (min (D / (exact (3 / 4) * c.cp * c.g)) (most c a k), { shallow := 1, changed := 1 })
    else (min M (most c a k), { shallow := 1 })
  else
    let ground := -a.heat - c.Lv * a.moisture
    let M := max b.M (5 * ground / max 100 a.gh[k]!) * (1 + ε)
    (min M (if a.gh[k]! < 1500 then most c a k / (lit 1.05 * 3) else most c a k), { middle := 1 })

/-- The type of the convection after the ascent. -/
def newType (b : Draughts) : ℕ :=
  if b.found && (b.type == 1 || b.type == 2) then if c.depth ≤ a.ph[b.base]! - a.ph[b.top]! then 1 else 2 else b.type

/-- The draughts with the final strength, as `CUFLXN` gets them: those of `b` with the new numbers. -/
def scaled (departure : ℕ) (b : Draughts) : Draughts × Counts := Id.run do
  let b := { b with type := newType c a b }
  let mut n : Counts := {}
  let mut M := b.M
  if b.found then (M, n) := if b.type == 1 then deep c a departure b else other c a b
  let mut (up, down, start) := (b.up, b.down, b.start)
  if b.sinks then
    if b.type == 1 || b.type == 2 then
      let f := M / max b.M (lit 1e-10)
      down := down.map (·.map (· * f))
    n := { n with sinking := 1 }
    if start ≤ b.top then start := b.top + 1
    -- The last flux is what leaves the downdraught.
    down := down.mapIdx fun i x => x.mapIdx fun k y =>
      if 2 ≤ k && (k < start || (i + 1 == down.size && k == start)) then 0 else y
  if b.found then
    let base := b.base
    let first := Nat.max 2 (b.top - 1)
    let mass := b.Mu.mapIdx fun k y => if base < k then
      b.Mu[base]! * ((a.ph[layers + 1]! - a.ph[k]!) / (a.ph[layers + 1]! - a.ph[base]!)) else y
    let s₀ := M / max (lit 1e-8) b.M
    let mut s := s₀
    for k in List.range' first (layers + 1 - first) do
      let l := min (most c a k) 2
      if l < mass[k]! * s then
        s := max (min s (l / mass[k]!)) (lit 1e-10)
        n := if base ≤ k then { n with base := 1 } else { n with above := 1 }
    up := (up.set! 0 mass).map (·.mapIdx fun k y => if first ≤ k && k ≤ base then y * s else y)
  let stop := b.type == 2 && b.base == b.top && layers - 1 ≤ b.base
  if stop then n := { n with stop := 1 }
  return ({ b with up, down, start, found := b.found && !stop, type := if stop then 0 else b.type }, n)

end

def add (m n : Counts) : Counts :=
  ⟨m.deep + n.deep, m.shallow + n.shallow, m.middle + n.middle, m.sinking + n.sinking, m.moist + n.moist,
    m.fast + n.fast, m.weak + n.weak, m.strong + n.strong, m.least + n.least, m.most + n.most, m.night + n.night,
    m.land + n.land, m.sea + n.sea, m.lowest + n.lowest, m.base + n.base, m.above + n.above, m.changed + n.changed,
    m.stop + n.stop⟩

def upward : Array (String × String) := #[("mfu", "mass flux, updraught"), ("mfus", "heat flux, updraught"),
  ("mfuq", "vapour flux, updraught"), ("mful", "cloud water flux"), ("dmfup", "rain made in the updraught"),
  ("plude", "cloud water that leaves"), ("liquid", "liquid part"), ("ice", "ice part"),
  ("mfude", "air that leaves the updraught")]

def downward : Array (String × String) := #[("mfd", "mass flux, downdraught"), ("mfds", "heat flux, downdraught"),
  ("mfdq", "vapour flux, downdraught"), ("dmfdp", "evaporation in the downdraught"),
  ("mfdde", "air that leaves the downdraught")]

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 9
  let x := const.map exact
  let mut count : Counts := {}
  for run in [0, 1, 2, 3] do
    let c : Constants := ⟨x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, exact (← d.values path "step" run 0 1)[0]!,
      exact (← d.values path "depth" run 0 1)[0]!, const[6]!.num.toNat, const[7]!.num.toNat, const[8]!.num.toNat⟩
    for i in List.range 40 do
      let col := 40 * run + i + 1
      let get (name : String) (size : ℕ := layers) :=
        return #[(0 : Approx)] ++ (← d.values path name col 0 size).map exact
      let one (name : String) := return (← get name 1)[1]!
      let int (name : String) := return (← d.values path name col 0 1)[0]!.num.toNat
      let flag (name : String) := return (← int name) == 1
      let a : Column := ⟨← get "ten", ← get "qen", ← get "qs", ← get "p", ← get "geo", ← get "ph" (layers + 1),
        ← get "geoh" (layers + 1), ← get "th", ← get "qh", ← get "wu", ← get "wv", ← get "omega", ← get "tent",
        ← get "tenq", ← get "tenta", ← get "tenqa", ← one "area", ← one "heat", ← one "moisture", ← flag "land"⟩
      let found ← flag "cum0"
      -- Without a cloud base the numbers of CUBASEN can be negative, and nothing uses them.
      let level (name : String) := if found then int name else return 0
      let b : Base := ⟨found, ← level "base0", ← level "top0", ← level "departure", ← get "tu0", ← get "qu0",
        ← get "lu0"⟩
      let (M, type, goes) := firstGuess c a b
      let same (text : String) (got want : ℕ) : IO Unit := unless got == want do
        throw (.userError s!"{path}: column {col}: {text} {got} instead of {want}")
      let number (b : Bool) : ℕ := if b then 1 else 0
      same "first type" (← int "type1") type
      same "first flag" (← int "cum1") (number goes)
      check rows path "CUMASTRN" "first guess" (← d.values path "first0" col 0 1) #[M.val.toRat]
        (fun _ => 2 * M.err) 1e-6
      let r : Draughts := ⟨← flag "cum2", ← flag "down", ← int "type2", ← int "base", ← int "top", ← int "kdown0",
        ← one "first", ← one "wmean", ← get "tu", ← get "qu", ← get "lu", ← get "td", ← get "qd",
        ← upward.mapM fun v => get (v.1 ++ "0"), ← downward.mapM fun v => get (v.1 ++ "0")⟩
      let (r, n) := scaled c a b.departure r
      count := add count n
      same "type" (← int "type3") r.type
      same "flag" (← int "cum3") (number r.found)
      same "start of the downdraught" (← int "kdown") r.start
      for (v, w) in (upward.zip r.up) ++ (downward.zip r.down) do
        let w := w.extract 1 (layers + 1)
        check rows path "CUMASTRN" v.2 (← d.values path v.1 col 0 layers) (w.map (·.val.toRat))
          (fun i => 2 * w[i]!.err) 1e-6
  IO.println s!"After the ascent {count.deep} columns have deep convection, {count.shallow} shallow and \
    {count.middle} mid-level convection, and {count.sinking} have a downdraught. Of the deep ones, the departure level \
    is in the lowest 50 hPa in {count.land} over land and {count.sea} over sea. The air is close to saturation in \
    {count.moist}, and rises very fast in {count.fast} of these. At least 5 % of the CAPE counts: that decides in \
    {count.weak}, and the upper limit in {count.strong}. The time scale is at its lower limit in {count.least} and at \
    its upper limit in {count.most}. The mass flux has its least value in {count.lowest}. In {count.changed} shallow \
    columns the other value of the energy replaces a small one. The final limits act at the cloud base or below in \
    {count.base} columns and above it in {count.above}. A cloud at the lowest levels is given up in {count.stop}.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the last part of the main routine of the convection scheme with its definition

Usage: `lake env lean --run convection/Rest.lean FILE.out...`, for the second file written by `closure.F90`.

The formulas of `WindInDraughts.lean`, `DetrainmentCorrection.lean` and `ConvectiveMomentum.lean` are repeated with 200
binary digits after the point. Nothing proves that this is correct. The estimates of the rounding errors are those of
`RunningError.lean`. They are not proved.

What `CUFLXN`, `CUDTDQN` and `CUDUDV` return is taken from the Fortran as exact, and so are the temperature, humidity
and cloud water of the draughts that `CUASCN` and `CUDDRAFN` return, and the level where the air departs. The program
computes what `CUMASTRN` does between them and after them.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- Changes below this, in kg per m² and s, are not counted, because rounding makes them. -/
def small : Approx := lit 1e-12

structure Constants where
  (cp r g Rd dt : Approx)

/-- A column. Level `k` is at index `k`, and index 0 is not used. -/
structure Column where
  (t q p ph gh th qh u v : Array Approx)
  (found sinks : Bool)
  (type base top start departure : ℕ)

/-- The fluxes, as in the arguments of `CUFLXN`. -/
structure Fluxes where
  (up down sUp sDown qUp qDown l rain cloud liquid ice leavesUp leavesDown : Array Approx)
  deriving Inhabited

structure Counts where
  (columns thinner thinnerDown lowered doubled raised emptied slower : ℕ := 0)

def add (m n : Counts) : Counts :=
  ⟨m.columns + n.columns, m.thinner + n.thinner, m.thinnerDown + n.thinnerDown,
    m.lowered + n.lowered, m.doubled + n.doubled, m.raised + n.raised, m.emptied + n.emptied, m.slower + n.slower⟩

section

variable (c : Constants) (a : Column)

def levels (first last : ℕ) : List ℕ := List.range' first (last + 1 - first)

/-- The corrections between `CUFLXN` and `CUDTDQN`. `fall` is the flux of rain and snow, and `snde` what of it the cloud
scheme gets. -/
def corrected (f : Fluxes) (fall snde : ℕ → Approx) : Fluxes × Counts := Id.run do
  let mut f := f
  let mut n : Counts := { columns := if a.found then 1 else 0 }
  for k in levels 2 (layers - 1) do
    if a.sinks && a.start ≤ k + 1 then
      let e := -f.down[k]! + f.down[k - 1]! + f.leavesDown[k]!
      if e < 0 then
        f := { f with leavesDown := f.leavesDown.modify k (· - e) }
        if e < -small then n := { n with thinnerDown := n.thinnerDown + 1 }
    if a.found && a.top ≤ k + 1 then
      let e := f.up[k]! - f.up[k + 1]! + f.leavesUp[k]!
      if e < 0 then
        f := { f with leavesUp := f.leavesUp.modify k (· - e) }
        if e < -small then n := { n with thinner := n.thinner + 1 }
      f := { f with rain := f.rain.set! k (fall (k + 1) - fall k) }
  if a.sinks then
    let (k, j) := (a.start, Nat.min (a.start + 1) layers)
    if f.qDown[k]! < lit 0.3 * f.qDown[j]! then
      f := { f with down := f.down.set! k (lit 0.3 * f.down[j]!) }
      n := { n with lowered := 1 }
  for k in levels 2 layers do
    if a.found && a.top ≤ k + 1 && k < a.base then
      let z := c.dt * c.g / (a.ph[k + 1]! - a.ph[k]!)
      let d := f.cloud[k]!
      let s := f.qUp[k + 1]! + f.qDown[k + 1]! - f.qUp[k]! - f.qDown[k]! + f.l[k + 1]! - f.l[k]! + f.rain[k]! - snde k
      let q := a.q[k]! + (s - d) * z
      if q < 0 && 0 < d then
        let x := min (-q / z) d
        let part (y : Approx) := y + x * y / (d + x)
        f := { f with cloud := f.cloud.set! k (d + x), liquid := f.liquid.modify k part, ice := f.ice.modify k part }
        n := if x < d then { n with raised := n.raised + 1 } else { n with doubled := n.doubled + 1 }
      if f.cloud[k]! < 0 then
        f := { f with cloud := f.cloud.set! k 0, liquid := f.liquid.set! k 0, ice := f.ice.set! k 0 }
        n := { n with emptied := n.emptied + 1 }
    if !a.found then f := { f with leavesUp := f.leavesUp.set! k 0 }
    if f.down[k - 1]! ≤ 0 && 0 ≤ f.down[k - 1]! then f := { f with leavesDown := f.leavesDown.set! k 0 }
  return (f, n)

/-- Temperature and humidity of the draughts for the implicit solution, and the whole fluxes, with the part that the air
around would carry. -/
def whole (f : Fluxes) (T Q Td Qd : Array Approx) :
    Fluxes × (Array Approx × Array Approx × Array Approx × Array Approx) := Id.run do
  let mut (f, T, Q, Td, Qd) := (f, T, Q, Td, Qd)
  if !a.found then return (f, T, Q, Td, Qd)
  for k in levels 2 layers do
    let (M, N) := (f.up[k]!, f.down[k]!)
    let heat (M T : Approx) := M * (c.cp * T + a.gh[k]!)
    if a.base < k then
      let x := 1 / max (lit 1e-15) M
      Q := Q.set! k (a.qh[k]! + f.qUp[k]! * x)
      T := T.set! k (a.th[k]! + f.sUp[k]! * x * (1 / c.cp))
      if a.sinks then
        let y := 1 / min (-(lit 1e-15)) N
        Qd := Qd.set! k (a.qh[k]! + f.qDown[k]! * y)
        Td := Td.set! k (a.th[k]! + f.sDown[k]! * y * (1 / c.cp))
    if a.top ≤ k then
      f := { f with sUp := f.sUp.set! k (heat M T[k]!), qUp := f.qUp.set! k (M * Q[k]!) }
      if a.sinks || k ≤ a.base then
        f := { f with sDown := f.sDown.set! k (heat N Td[k]!), qDown := f.qDown.set! k (N * Qd[k]!) }
  return (f, T, Q, Td, Qd)

/-- The wind in the draughts and the factor of the mass fluxes, `u` being the wind around. -/
def winds (f : Fluxes) (u : Array Approx) :
    Array Approx × Array Approx × Array Approx × Array Approx × Counts := Id.run do
  -- What `CUININ` begins with.
  let mut up := #[0] ++ (Array.range layers).map fun i => u[Nat.max i 1]!
  let mut down := up
  let mut n : Counts := {}
  if !a.found then return (up, down, f.up, f.down, n)
  let least := lit 1e-8
  let b := a.base
  up := up.set! b (if a.type < 3 then u[a.departure - 1]! else u[b - 1]!)
  for k in (levels a.top (b - 1)).reverse do
    let D := f.leavesUp[k]!
    let E := f.up[k]! - f.up[k + 1]! + D
    up := up.set! k ((up[k + 1]! * f.up[k + 1]! + E * u[k]! - D * up[k + 1]!) * (1 / max least f.up[k]!))
  for k in levels 3 layers do
    if k == a.start then down := down.set! k (exact (1 / 2) * (up[k]! + u[k - 1]!))
    if a.start < k then
      let D := f.leavesDown[k]!
      let E := -f.down[k]! + f.down[k - 1]! + D
      down := down.set! k ((down[k - 1]! * f.down[k - 1]! - E * u[k - 1]! + D * down[k - 1]!)
        * (1 / min (-least) f.down[k]!))
  let mut s : Approx := 1
  for k in levels (Nat.max 2 a.top) layers do
    let l := (a.ph[k]! - a.ph[k - 1]!) * (1 / (c.g * c.dt))
    if l < f.up[k]! then s := min s (l / f.up[k]!)
  if s < 1 then n := { n with slower := 1 }
  let scale (x : Array Approx) := x.mapIdx fun k y => if a.top ≤ k + 1 then y * s else y
  let (M, N₀) := (scale f.up, scale f.down)
  let mut N := N₀
  let F := M[b]! * (up[b]! - u[b - 1]!)
  let slow (x : Approx) := x - min (max x (-x)) (lit 0.3) * (if 0 ≤ x then 1 else -1)
  for k in levels 2 layers do
    if b < k then
      let z := (a.ph[layers + 1]! - a.ph[k]!) / (a.ph[layers + 1]! - a.ph[b]!)
      let z := if a.type == 3 then z * z else z
      up := up.set! k (u[k - 1]! + F * z * (1 / max least M[k]!))
      N := N.set! k (N₀[b]! * z)
      down := down.set! k (u[k - 1]! + down[b]! - u[b - 1]!)
    if a.top ≤ k then up := up.modify k slow
  return (up, down, M, N, n)

end

/-- `x ^ b`, for `x` up to 64 times `e`. -/
def powerTo (b : ℚ) (x : Approx) : Approx :=
  if x ≤ 0 then 0 else power (x / 64) b * exp (-(6 * log (exact (1 / 2)) * exact b))

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let x := (← d.values path "const" 0 0 4).map exact
  let mut count : Counts := {}
  for run in [0, 1, 2, 3] do
    let c : Constants := ⟨x[0]!, x[1]!, x[2]!, x[3]!, exact (← d.values path "step" run 0 1)[0]!⟩
    for i in List.range 40 do
      let col := 40 * run + i + 1
      let get (name : String) (size : ℕ := layers) :=
        return #[(0 : Approx)] ++ (← d.values path name col 0 size).map exact
      let int (name : String) := return (← d.values path name col 0 1)[0]!.num.toNat
      let flag (name : String) := return (← int name) == 1
      let found ← flag "cum"
      let level (name : String) := if found then int name else return 0
      let a : Column := ⟨← get "ten", ← get "qen", ← get "p", ← get "ph" (layers + 1), ← get "geoh" (layers + 1),
        ← get "th", ← get "qh", ← get "wu", ← get "wv", found, ← flag "down", ← int "type", ← level "base",
        ← level "top", ← int "kdown", ← level "departure"⟩
      let fluxes (s : String) (leaves : Bool) : IO Fluxes := return ⟨← get ("mfu" ++ s), ← get ("mfd" ++ s),
        ← get ("mfus" ++ s), ← get ("mfds" ++ s), ← get ("mfuq" ++ s), ← get ("mfdq" ++ s), ← get ("mful" ++ s),
        ← get ("dmfup" ++ s), ← get ("plude" ++ s), ← get ("liquid" ++ s), ← get ("ice" ++ s),
        ← if leaves then get ("mfude" ++ s) else pure #[], ← if leaves then get ("mfdde" ++ s) else pure #[]⟩
      let test (text name : String) (w : Array Approx) (limit : Float := 1e-11) : IO Unit := do
        let got ← d.values path name col 0 (w.size - 1)
        let w := w.extract 1 w.size
        check rows path "CUMASTRN" text got (w.map (·.val.toRat)) (fun i => 2 * w[i]!.err) limit
      let (rain, snow) := (← get "flxr" (layers + 1), ← get "flxs" (layers + 1))
      let (fell, fellSnow) := (← get "rains", ← get "snows")
      let (f, n) := corrected c a (← fluxes "2" true) (fun k => rain[k]! + snow[k]!)
        (fun k => fell[k]! + fellSnow[k]!)
      let (w, T, Q, Td, Qd) := whole c a f (← get "tu") (← get "qu") (← get "td") (← get "qd")
      let given (k : ℕ) := a.found && a.top ≤ k + 1
      let only (x y : Array Approx) := x.mapIdx fun k v => if given k then v else y[k]!
      let none := Array.replicate (layers + 1) (0 : Approx)
      for (text, name, v) in [("mass flux, updraught", "mfu3", w.up), ("mass flux, downdraught", "mfd3", w.down),
          ("whole heat flux, updraught", "mfus3", w.sUp), ("whole heat flux, downdraught", "mfds3", w.sDown),
          ("whole vapour flux, updraught", "mfuq3", w.qUp), ("whole vapour flux, downdraught", "mfdq3", w.qDown),
          ("cloud water flux", "mful3", w.l),
          ("precipitation that forms", "dmfup3", w.rain), ("temperature of the updraught", "tuo", only T a.t),
          ("humidity of the updraught", "quo", only Q a.q), ("cloud water that leaves", "pludeo", only w.cloud none),
          ("liquid part", "liquido", only w.liquid none), ("ice part", "iceo", only w.ice none)] do
        test text name v
      -- The wind.
      let (uu, ud, M, N, n') := winds c a f a.u
      let (vu, vd, _) := winds c a f a.v
      count := add count (add n n')
      test "mass flux for the momentum, updraught" "mfu4" M
      test "mass flux for the momentum, downdraught" "mfd4" N
      -- Above the top the routine leaves the wind of the updraught as it was.
      test "wind of the updraught, `ZUU`" "uu" uu 1e-6
      test "wind of the updraught, `ZVU`" "vu" vu 1e-6
      test "wind of the downdraught, `ZUD`" "ud" ud 1e-6
      test "wind of the downdraught, `ZVD`" "vd" vd 1e-6
      -- The heat from friction.
      let (u₀, v₀, u₁, v₁) := (← get "tenu0", ← get "tenv0", ← get "tenu1", ← get "tenv1")
      let (du, dv) := (fun k => u₁[k]! - u₀[k]!, fun k => v₁[k]! - v₀[k]!)
      let size (k : ℕ) := sqrt (du k * du k + dv k * dv k)
      let sum (g : ℕ → Approx) := (levels 1 layers).foldl
        (fun s k => if given k then s + g k * (a.ph[k + 1]! - a.ph[k]!) else s) 0
      let lost := sum fun k => -(a.u[k]! * du k + a.v[k]! * dv k)
      let change := sum size
      test "energy lost by friction" "vdis" #[0, lost * (1 / c.g)]
      test "rate of change of temperature" "tent2" <| (← get "tent1").mapIdx fun k y =>
        if given k then y + 1 / c.cp * lost * size k / max (lit 1e-15) change else y
      -- What the routine returns for other parts of the model.
      let density (k : ℕ) := c.Rd * a.t[k]! * (1 + c.r * a.q[k]!) / a.p[k]!
      let out (g : ℕ → Approx) : Array Approx :=
        (Array.range (layers + 1)).map fun k => if 0 < k && given k then g k else 0
      let perHeight (x : Array Approx) := out fun k => x[k]! * (c.g / (a.gh[k]! - a.gh[k + 1]!))
      let leaving (X Y E : Array Approx) := out fun k =>
        let (i, j) := (Nat.min (k + 1) layers, Nat.max (k - 1) 1)
        f.leavesUp[k]! * (X[i]! - E[i]!) + f.leavesDown[k]! * (Y[j]! - E[j]!)
      test "excess humidity that leaves" "excessq" (leaving Q Qd a.qh)
      test "excess temperature that leaves" "excesst" (leaving T Td a.th)
      test "air that leaves the updraught" "mfudeo" (perHeight f.leavesUp)
      test "air that leaves the downdraught" "mfddeo" (perHeight f.leavesDown)
      test "mass flux returned, updraught" "mfuo" (only f.up none)
      test "mass flux returned, downdraught" "mfdo" (only f.down none)
      for (text, name, v) in [("cloud water in the updraught", "luo", ← get "lu"),
          ("heat from phase changes", "entho", ← get "enth"), ("rain for the cloud scheme", "rainso", fell),
          ("snow for the cloud scheme", "snowso", fellSnow)] do
        test text name (only v none)
      test "rain in the air" "rsudr" <| out fun k =>
        lit 1e-3 * density k * powerTo (1 / 1.15) (rain[k]! * 3600 * (1 / lit 20.89))
      test "snow in the air" "rsuds" <| out fun k =>
        exact (1 / 2) * lit 1e-3 * density k * powerTo (1 / 1.1) (10 * snow[k]! * 3600 * (1 / lit 29.51))
      test "dissipation" "diss" <| out fun k =>
        let x := a.u[k]! * du k + a.v[k]! * dv k
        powerTo single (max x (-x))
  IO.println s!"{count.columns} columns have convection. By more than rounding, the correction of the air that \
    leaves acts at {count.thinner} levels in the updraught and at {count.thinnerDown} in the downdraught. The mass \
    flux at the start of the downdraught is made smaller in {count.lowered} columns. The correction against negative \
    humidity doubles the cloud water that leaves at {count.doubled} levels and increases it by less at {count.raised}. \
    At {count.emptied} levels this water is set to zero. In {count.slower} columns the mass flux is reduced for the \
    momentum.\n"
where
  /-- 0.3333 in single precision, as the Fortran has it. -/
  single : ℚ := 2795923 / 2 ^ 23

def main (args : List String) : IO UInt32 := compareAll compareFile args

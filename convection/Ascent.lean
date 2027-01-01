import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison

/-!
# Compare the ascent of the updraught in OpenIFS with its definition

Usage: `lake env lean --run convection/Ascent.lean FILE.out...`, for files written by `ascent.F90`.

The formulas of `Updraught.lean`, `ConvectiveRain.lean` and, for the condensation, `ConvectiveAdjustment.lean` are
repeated with 200 binary digits after the point. Nothing proves that this is correct. Their order from level to level,
the fluxes and the mean speed of the updraught are written here.

Each level is computed from the numbers that the Fortran has at the level below. So errors do not grow on the way up,
and agreement at all levels means agreement of the whole ascent. Only the buoyancy and the air that enters next are
carried on from our own numbers, for one level.

Each number carries an estimate of the error that the Fortran makes in it: what rounding adds in each operation, and
what comes from the numbers before, to first order. The estimates are not proved.
-/

open Bjerknes.Numeric

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)

/-! ### Numbers with an estimate of the error -/

structure Approx where
  val : Fix
  err : Float := 0
deriving Inhabited

namespace Approx

/-- The absolute value, rounded. -/
def size (x : Fix) : Float :=
  let n := x.raw.natAbs
  let s := n.log2 - 60
  (Float.ofNat (n >>> s)).scaleB ((s : Int) - 200)

/-- A result, with the error `e` from the numbers before and `k` roundings. -/
def round (x : Fix) (e : Float) (k : Float := 1) : Approx := ⟨x, e + k * u * size x⟩

instance : Add Approx := ⟨fun a b => round (a.val + b.val) (a.err + b.err)⟩
instance : Sub Approx := ⟨fun a b => round (a.val - b.val) (a.err + b.err)⟩
instance : Neg Approx := ⟨fun a => ⟨-a.val, a.err⟩⟩
instance : Mul Approx := ⟨fun a b => round (a.val * b.val) (size a.val * b.err + size b.val * a.err + a.err * b.err)⟩
instance : Div Approx := ⟨fun a b =>
  let q := a.val / b.val
  round q ((a.err + size q * b.err) / (size b.val - b.err).abs)⟩
instance (n : Nat) : OfNat Approx n := ⟨⟨Fix.ofInt n, 0⟩⟩
/-- A number of the Fortran, without error. -/
def exact (x : ℚ) : Approx := ⟨dec x, 0⟩
/-- A constant that the Fortran rounds. -/
def lit (x : ℚ) : Approx := round (dec x) 0 2
instance : LT Approx := ⟨fun a b => a.val < b.val⟩
instance : LE Approx := ⟨fun a b => a.val ≤ b.val⟩
instance (a b : Approx) : Decidable (a < b) := inferInstanceAs (Decidable (a.val < b.val))
instance (a b : Approx) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))
/-- The larger number. The other matters only if the errors can change the order. -/
def max (a b : Approx) : Approx :=
  let (a, b) := if a < b then (b, a) else (a, b)
  if a.err + b.err < size (a.val - b.val) then a else ⟨a.val, Max.max a.err b.err⟩
def min (a b : Approx) : Approx := -(max (-a) (-b))
def exp (a : Approx) : Approx :=
  -- Below -200 the result does not matter beside 1.
  if a.val < Fix.ofInt (-200) then ⟨0, 1e-80⟩ else
    let y := Fix.exp a.val
    round y (1.1 * size y * a.err) 2
def sqrt (a : Approx) : Approx :=
  let y := Fix.sqrt (most a.val 0)
  round y (if size a.val ≤ 2 * a.err then (3 * a.err).sqrt else a.err / size y)
/-- `a ^ 0.2` for `a` between 0 and 1. -/
def fifthRoot (a : Approx) : Approx :=
  let y := Fix.exp (Fix.log a.val / 5)
  round y (size y * a.err / (4 * size a.val)) 4

end Approx
open Approx

/-! ### The formulas -/

structure Constants where
  (e₀ r Lv Ls Lf cp g dt cfl entr shallow detr conv least limit trace : Approx)
  high : ℕ

/-- `FOEALFCU`, for a mix down to -38 °C. Above 0 °C the Fortran gives exactly 1, with these constants, and
below -38 °C exactly 0. -/
def liquid (T : Approx) : Approx :=
  if lit 273.16 < T then 1 else if T < lit (273.16 - 38) then 0 else
  let x := (max (lit (273.16 - 38)) (min (lit 273.16) T) - lit (273.16 - 38)) / 38
  min 1 (x * x)

/-- One step of `ConvectiveAdjustment.lean`. The result also says whether vapour condenses. -/
def step (c : Constants) (p : Approx) (l : Approx → Approx) (y : Approx × Approx) : (Approx × Approx) × Bool :=
  let (T, q) := y
  let w := l T
  let (v, i) := (T - lit 32.19, T - lit (-0.7))
  let over := w * exp (lit 17.502 * (T - lit 273.16) / v) + (1 - w) * exp (lit 22.587 * (T - lit 273.16) / i)
  let x := min (exact (1 / 2)) (c.e₀ * over / p)
  let z := 1 - c.r * x
  let slope := w * (lit (17.502 * (273.16 - 32.19)) * c.Lv / (v * v))
    + (1 - w) * (lit (22.587 * (273.16 + 0.7)) * c.Ls / (i * i))
  let d := (q * (z * z) - x * z) / (z * z + x * slope)
  ((T + (w * c.Lv + (1 - w) * c.Ls) * d, q - d), 0 < d)

/-- The names of what the routine returns at each level. -/
def names : List (String × String) :=
  [("tu", "temperature"), ("qu", "humidity"), ("lu", "cloud water"), ("rain", "precipitation in the air"),
    ("mfu", "mass flux"), ("glac", "freezing"), ("mfus", "flux of dry static energy"), ("mfuq", "flux of vapour"),
    ("mful", "flux of cloud water"), ("lude", "cloud water that leaves"), ("ludel", "of it liquid"),
    ("ludei", "of it ice"), ("mfup", "new precipitation"), ("mfen", "air that enters less air that leaves"),
    ("rate", "air that leaves"), ("kin", "kinetic energy"), ("th", "temperature around"), ("qh", "humidity around")]

abbrev Profiles := Std.HashMap String (Array Approx)
def Profiles.at (p : Profiles) (name : String) (i : ℕ) : Approx := (p.getD name #[]).getD i 0

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let k := (← d.values path "const" 0 0 17)
  let a := k.map exact
  let c : Constants := {
    e₀ := a[0]!, r := a[1]!, Lv := a[2]!, Ls := a[3]!, Lf := a[4]!, cp := a[5]!, g := a[6]!, dt := a[7]!, cfl := a[8]!
    entr := a[9]!, shallow := a[10]!, detr := a[11]!, conv := a[12]!, least := a[13]!, limit := a[14]!, trace := a[15]!
    high := k[16]!.num.toNat }
  let mut counts : Std.HashMap String ℕ := {}
  for col in columns do
    let one (name : String) := return (← d.values path name col 0 1)[0]!
    let get (name : String) : IO (Array ℚ) := return #[0] ++ (← d.values path name col 0 layers)
    let input (name : String) := return (← get name).map exact
    -- Levels count from 1, as in the Fortran.
    let (ph, gh) := (#[0] ++ (← d.values path "ph" col 0 (layers + 1)).map exact,
      #[0] ++ (← d.values path "geoh" col 0 (layers + 1)).map exact)
    let (ten, qen, qs, lit₀, geo, pap, vervel) := (← input "ten", ← input "qen", ← input "qs", ← input "lit",
      ← input "geo", ← input "pap", ← input "vervel")
    let mut f : Profiles := {}
    for (n, _) in names do f := f.insert n (← input n)
    let depart := (← one "depart").num.toNat
    -- What we expect, at first what the routine gets or the zeros that it sets.
    let mut want : Profiles := {}
    for (n, _) in names do want := want.insert n (Array.replicate (layers + 1) 0)
    for (n, m) in [("tu", "tu0"), ("qu", "qu0"), ("th", "th0"), ("qh", "qh0")] do want := want.insert n (← input m)
    let mut lab := (← get "lab0").map fun x => x.num.toNat
    let mut kind := (← one "kind0").num.toNat
    let mut active : Bool := 0 < kind
    let mut base := (← one "base0").num.toNat
    let mut top := base
    let mut mfub := exact (← one "mfub0")
    let allLiquid := 1 < kind
    unless active do
      want := want.insert "qu" (want["qu"]!.set! layers 0)
      (lab, mfub, base, top) := (Array.replicate (layers + 1) 0, 0, 0, 0)
    if active then
      let s := c.cp * (want.at "tu" base) + gh[base]!
      let l := exact ((← get "lu0")[base]!)
      let w := exact (← one "wbase")
      for (n, x) in [("lu", l), ("mfu", mfub), ("mfus", mfub * s), ("mfuq", mfub * (want.at "qu" base)),
          ("mful", mfub * l), ("kin", exact (1 / 2) * (w * w))] do
        want := want.insert n (want[n]!.set! base x)
    let mut (buoyancy, next, wsum, psum) := ((0 : Approx), (0 : Approx), (0 : Approx), (0 : Approx))
    for j in [3:layers] do
      let k := layers + 2 - j
      let b := k + 1
      let set (w : Profiles) (i : ℕ) (l : List (String × Approx)) : Profiles :=
        l.foldl (fun w (n, x) => w.insert n (w[n]!.set! i x)) w
      let g (n : String) : Approx := (f.at n b)
      let relative (i : ℕ) := min 1 (qen[i]! / qs[i]!)
      let dz (i : ℕ) := (gh[i]! - gh[i + 1]!) / c.g
      let most := (ph[k]! - ph[k - 1]!) * (c.cfl / (c.g * c.dt))
      -- `CUBASMCN`: mid-level convection may begin in moist air.
      if !active && lab[b]! == 0 && c.high < k && lit 0.8 * qs[k]! < qen[k]! then
        let T := (c.cp * ten[k]! + geo[k]! - gh[b]!) / c.cp
        mfub := min (max (lit 1e-6) (-vervel[k]! / c.g)) c.limit
        counts := counts.alter "lifted" fun n => some (n.getD 0 + 1)
        want := set want b [("tu", T), ("qu", qen[k]!), ("lu", 0), ("mfu", mfub), ("mfus", mfub * (c.cp * T + gh[b]!)),
          ("mfuq", mfub * qen[k]!), ("mful", 0), ("mfup", 0), ("rain", 0)]
        (base, kind, lab) := (k, 3, lab.set! b 1)
      if lab[b]! == 0 then lab := lab.set! k 0
      let works := (active && lab[b]! == 2) || (kind == 3 && lab[b]! == 1)
      if kind == 3 && k == base && most < mfub then
        let s := most / mfub
        counts := counts.alter "weaker" fun n => some (n.getD 0 + 1)
        want := set want b (["mfu", "mfus", "mfuq"].map fun n => (n, (want.at n b) * s))
        mfub := most
      let below := depart < k
      if works then
        let m := g "mfu"
        let mut enters : Approx := 0
        let mut leaves : Approx := if active && k < base then c.detr * (m * dz k) else 0
        leaves := min leaves (lit 0.75 * m)
        if k == base then next := min (lit 0.4) (c.entr * (1 - relative k) * dz k) * m
        if k < base then
          let over := max (m - most) 0
          wsum := wsum + g "kin" * (pap[b]! - pap[k]!)
          psum := psum + pap[b]! - pap[k]!
          enters := next
          if 2 ≤ kind then
            enters := c.shallow * enters
            leaves := enters
          leaves := leaves * (lit 1.6 - relative k)
          -- `Updraught.lean`.
          let change := max (m + enters - leaves - most) 0
          if 0 < change then counts := counts.alter "limited" fun n => some (n.getD 0 + 1)
          let less := max (change - over) 0
          enters := enters - less
          leaves := leaves + (change - less)
        let mut flux := m + enters - leaves
        let net := enters - leaves
        let share := 1 / max c.least flux
        -- An error in what enters or leaves changes the mixture only as far as that air differs from it.
        let mix (up around carried : Approx) : Approx :=
          let (i, o) := (exact enters.val.toRat, exact leaves.val.toRat)
          let x := (carried + around * i - up * o) / max c.least (m + i - o)
          let e := size (around.val - x.val) * enters.err + size (up.val - x.val) * leaves.err
          ⟨x.val, x.err + e * size share.val⟩
        let cloudy := if c.trace < lit₀[k]! then lit₀[k]! else 0
        let mut l := mix (g "lu") cloudy (g "mful")
        let mut q := mix (g "qu") (f.at "qh" b) (g "mfuq")
        let mut T := (mix (c.cp * g "tu" + gh[b]!) (c.cp * (f.at "th" b) + gh[b]!) (g "mfus") - gh[k]!) / c.cp
        T := min 400 (max 100 T)
        let mut lude := g "lu" * leaves
        let mut rain := g "rain" * max 0 (m - leaves) * share
        let (q₀, l₀) := (q, l)
        if below then throw (.userError s!"{path}: column {col}: the ascent begins above the level where air departs")
        let part := if allLiquid then fun _ => 1 else liquid
        let (y, condenses) := step c ph[k]! part (T, q)
        let mut freezing : Approx := 0
        let mut kin : Approx := 0
        let mut rate : Approx := 0
        let mut newRain : Approx := 0
        let mut goes := false
        if condenses then
          (T, q) := (step c ph[k]! part y).1
          let rainFreezes := if ten[k]! ≤ lit 273.16 then liquid ten[k]! * g "mfup" / max c.least m else 0
          freezing := (if allLiquid then 0 else l * (liquid (g "tu") - liquid T)) + rainFreezes
          T := T + c.Lf * freezing
          lab := lab.set! k 2
          l := l + q₀ - q
          let up := T * (1 + c.r * q - g "lu" - g "rain")
          let old := buoyancy
          let (th, qh) := ((want.at "th" k), (want.at "qh" k))
          buoyancy := up - th * (1 + c.r * qh)
          if kind == 3 && lab[b]! == 1 then
            if lit (-0.5) < buoyancy then
              (active, top, kin) := (true, k, exact (1 / 2))
            else
              counts := counts.alter "heavy" fun n => some (n.getD 0 + 1)
              (lab, flux, lude, l) := (lab.set! k 0, 0, 0, 0)
          if lab[b]! == 2 then
            let mut (th, qh) := (th, qh)
            if buoyancy < lit (-0.1) then
              th := exact (1 / 2) * (ten[k]! + ten[k - 1]!)
              qh := exact (1 / 2) * (qen[k]! + qen[k - 1]!)
              want := set want k [("th", th), ("qh", qh)]
              buoyancy := up - th * (1 + c.r * qh)
            let mean := exact (1 / 2) * (buoyancy + old) / (th * (1 + c.r * qh))
            let mixed := if 0 < enters then enters else leaves
            let drag := min 1 ((1 + lit (3 / 8 * 0.506 / 0.2)) * mixed / max c.least m)
            kin := max (-1000) ((g "kin" * (1 - drag) + (gh[k]! - gh[b]!) / 3 * mean) / (1 + drag))
            if mean < 0 then
              let ratio := max 0 (min 1 (kin / max (lit 1e-3) (g "kin")))
              counts := counts.alter "slower" fun n => some (n.getD 0 + 1)
              leaves := max leaves (m * (1 - (lit 1.6 - relative k) * sqrt ratio))
              lude := g "lu" * leaves
              flux := m + enters - leaves
            next := 0
            if lit (-0.2) < buoyancy then
              let s := min 1 (qs[k]! / qs[base]!)
              next := min (lit 0.4) (c.entr * (lit 1.3 - relative (k - 1)) * dz (k - 1) * (s * s * s)) * flux
            let lapse := (ten[k - 1]! - ten[k]!) / ((geo[k - 1]! - geo[k]!) / c.g)
            if 0 < kin && 0 < flux && ((-2 : Approx) < buoyancy || lapse < lit (-3e-3)) then
              (top, goes) := (k, true)
            else
              let why := if 0 < kin && 0 < flux then "stable" else "end"
              counts := counts.alter why fun n => some (n.getD 0 + 1)
              (lab, flux, kin, leaves) := (lab.set! k 0, 0, 0, m)
              lude := g "lu" * leaves
            if 0 < m then rate := leaves
        else if kind == 2 then
          counts := counts.alter "dry" fun n => some (n.getD 0 + 1)
          (lab, flux, leaves) := (lab.set! k 0, 0, m)
          lude := g "lu" * leaves
          rate := leaves
        else
          counts := counts.alter (if kind == 3 then "dry3" else "dry1") fun n => some (n.getD 0 + 1)
        if goes && lit 3e-4 < l then
          let w := min 15 (sqrt (2 * max (exact (1 / 2)) (g "kin")))
          let speed := c.conv / c.g / (lit 0.75 * w) * (1 + lit 0.3 * liquid T)
          let ice := 1 + exact (1 / 2) * sqrt (min 33 (max (lit 268.16 - T) 0))
          let critical := lit 3e-4 / ice
          let D := speed * ice * (1 - exp (-(l / critical * (l / critical)))) * (gh[k]! - gh[b]!)
          -- `Updraught.lean`.
          let e := exp (-D)
          let stays := min (lit 5e-3) (max 0 (min l (l₀ * e + (l - l₀) / D * (1 - e))))
          if lit 5e-3 ≤ stays then counts := counts.alter "full" fun n => some (n.getD 0 + 1)
          newRain := max 0 (l - stays)
          rain := rain + newRain
          l := stays
        if goes && 0 < rain then
          let fast := lit 21.18 * fifthRoot rain
          let s := if allLiquid then 1 else liquid T
          let D := (s * fast + (1 - s) * (exact (1 / 2) * fast)) / min 15 (sqrt (2 * max (lit 0.1) kin))
          let e := exp (-D)
          rain := max 0 (min rain ((rain - newRain) * e + newRain / D * (1 - e)))
        let s := if allLiquid then 1 else liquid T
        want := set want k [("tu", T), ("qu", q), ("lu", l), ("rain", rain), ("mfu", flux), ("glac", freezing),
          ("mfus", (c.cp * T + gh[k]!) * flux), ("mfuq", q * flux), ("mful", l * flux), ("lude", lude),
          ("ludel", s * lude), ("ludei", (1 - s) * lude), ("mfup", newRain * flux), ("mfen", net),
          ("rate", rate), ("kin", kin)]
        counts := counts.alter "levels" fun n => some (n.getD 0 + 1)
      else if below then
        want := set want k [("tu", (want.at "th" k)), ("qu", (want.at "qh" k)), ("lu", 0)]
    -- The numbers, with a factor for another order of the operations.
    for (n, text) in names do
      let w := want[n]!.extract 1 (layers + 1)
      check rows path "CUASCN" text (← d.values path n col 0 layers) (w.map (·.val.toRat)) (fun i => 2 * w[i]!.err) 1e-7
    let code (n : ℕ) : ℚ := if active then n else if kind == 3 then n else -1
    let (isActive, highest) : ℚ × ℚ := if active then (1, top) else (0, -1)
    unless (← one "active") == isActive && (← one "kind") == kind && (← one "top") == highest
        && (← one "base") == code (Max.max base top) && (← get "lab") == lab.map (fun n : ℕ => (n : ℚ)) do
      throw (.userError s!"{path}: column {col}: the levels of the cloud are wrong: {kind} {active} {base} {top}")
    let speed := if active then sqrt (2 * max (lit 1e-2) (wsum / max 1 psum)) else wsum
    check rows path "CUASCN" "mean speed" #[← one "wmean"] #[speed.val.toRat] (fun _ => 2 * speed.err) 1e-7
    check rows path "CUASCN" "mass flux at the base" #[← one "mfub"] #[mfub.val.toRat] (fun _ => 2 * mfub.err) 1e-7
  let n (s : String) := counts.getD s 0
  IO.println s!"{n "levels"} levels of ascents. At {n "limited"} the limit for the mass flux acts, and at {n "slower"} \
    the draught slows down because it is heavier than the air around it. At {n "full"} levels it has the most cloud \
    water that the program allows. {n "end"} ascents end for lack of speed, {n "stable"} because the air is \
    too heavy in a stable layer, and {n "dry" + n "dry1"} because nothing condenses. Mid-level convection is tried \
    {n "lifted"} times. It ends at once {n "dry3"} times because nothing condenses, and {n "heavy"} times because the \
    air is too heavy.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

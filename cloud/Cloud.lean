import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.FixedPoint
import Bjerknes.Physics.HumidityBorrowing

/-!
# Compare routines of the cloud scheme of OpenIFS with their definitions

Usage: `lake env lean --run cloud/Cloud.lean FILE.out...`, for files written by `driver.F90`.

`lowered`, `raise` and `repaired` hold for any field. Here they are evaluated with fractions, on exactly the numbers that
`QNEGAT` read. The definitions in `Saturation.lean`, `SupersaturationCheck.lean` and `SaturationAdjustment.lean`
contain the exponential function. This program repeats their formulas with 200 binary digits after the point, under the
same names.

The estimates are multiples of the relative rounding error `u`, chosen to be safe. They are not proved.
-/

open Bjerknes.Physics Bjerknes.Numeric

/-- A decimal number. -/
def dec (x : ℚ) : Fix := .ofRat x

instance : LE Fix := ⟨fun x y => x.raw ≤ y.raw⟩
instance : LT Fix := ⟨fun x y => x.raw < y.raw⟩
instance (x y : Fix) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.raw ≤ y.raw))
instance (x y : Fix) : Decidable (x < y) := inferInstanceAs (Decidable (x.raw < y.raw))
def least (x y : Fix) : Fix := if x ≤ y then x else y
def most (x y : Fix) : Fix := if x ≤ y then y else x

/-! ### `Saturation.lean` -/

def zero : Fix := dec 273.16
def growth (c b T : Fix) : Fix := .exp (c * (T - zero) / (T - b))
def overLiquid (T : Fix) : Fix := growth (dec 17.502) (dec 32.19) T
def overIce (T : Fix) : Fix := growth (dec 22.587) (dec (-0.7)) T
def liquidPart (w T : Fix) : Fix :=
  let x := (most (zero - w) (least zero T) - (zero - w)) / w
  least 1 (x * x)
def overMixed (w T : Fix) : Fix := liquidPart w T * overLiquid T + (1 - liquidPart w T) * overIce T
def humidity (r x : Fix) : Fix := x / (1 - r * x)
def satur (w r e₀ p T : Fix) : Fix := humidity r (least (dec (1 / 2)) (e₀ * overMixed w T / p))

/-! ### `SupersaturationCheck.lean` -/

structure Layer where
  (r e₀ p Lv Ls s : Fix)

/-- The results of the check: changes of temperature, vapour, cloudy area, liquid and ice. -/
def supersaturationCheck (c : Layer) (ε q a T : Fix) (warmAll : Bool) : Array Fix := Id.run do
  let half := dec (1 / 2)
  let T := most T 160
  let a := most (least a 1) 0
  let l := liquidPart 23 T
  let x := least half (c.e₀ * overMixed 23 T / c.p)
  let inCloud := humidity c.r x
  let overPure := if zero < T then overLiquid T else overIce T
  let koop := least (least half (c.e₀ * overPure / c.p) * (dec 2.583 - dec 0.0048116 * T))
    (least half (c.e₀ * overLiquid T / c.p))
  let inClear := (humidity c.r koop + inCloud) / 2
  let bound (a : Fix) := a * inCloud + (1 - a) * inClear
  let (u, v) := (T - dec 32.19, T - dec (-0.7))
  let correction := 1 + inCloud / (1 - c.r * x) * (l * (dec 17.502 * (zero - dec 32.19) * c.Lv / (u * u))
    + (1 - l) * (dec 22.587 * (zero - dec (-0.7)) * c.Ls / (v * v)))
  let excess := most (q - bound a) 0
  let newCloud := if ε < excess then (1 - a) * (l + (1 - l) * c.s) else 0
  let condensed := if ε < excess then (q - bound (a + newCloud)) / correction else excess
  let addHeat := (l * c.Lv + (1 - l) * c.Ls) * condensed
  let part := if warmAll then if dec 235.16 ≤ T + addHeat then 1 else 0 else l
  return #[addHeat, -condensed, newCloud, condensed * part, condensed * (1 - part)]

/-! ### `SaturationAdjustment.lean` -/

/-- What the routine gets for one point. `T₀`, `q₀`, `a₀`, `l₀` and `i₀` are the state before the time step, and the names
with `'` the rates so far. -/
structure Point where
  (T₀ q₀ a₀ l₀ i₀ T' q' a' l' i' fT fq critical : Fix)

def tidyArea (a : Fix) : Fix := if least a 1 < dec 1e-8 then 0 else least a 1

/-- The rates of temperature, vapour, cloudy area, liquid and ice; then `saturationChange`,
`excess` and `newArea`. -/
def saturationAdjustment (c : Layer) (y : Point) (dt : Fix) : Array Fix := Id.run do
  let (ε, lmin, half) := (dec 1e-14, dec 1e-8, dec (1 / 2))
  let T := y.T₀ + dt * y.T'
  let q := y.q₀ + dt * y.q'
  let a := most 0 (least 1 (y.a₀ + dt * y.a'))
  let l := y.l₀ + dt * y.l'
  let i := y.i₀ + dt * y.i'
  let ratio (T : Fix) := least half (c.e₀ * overMixed 23 T / c.p)
  let inCloud (T : Fix) := humidity c.r (ratio T)
  let heat (T : Fix) := liquidPart 23 T * c.Lv + (1 - liquidPart 23 T) * c.Ls
  let correction (T : Fix) :=
    let (u, v) := (T - dec 32.19, T - dec (-0.7))
    1 + inCloud T / (1 - c.r * ratio T) * (liquidPart 23 T * (dec 17.502 * (zero - dec 32.19) * c.Lv / (u * u))
      + (1 - liquidPart 23 T) * (dec 22.587 * (zero - dec (-0.7)) * c.Ls / (v * v)))
  let newton (x : Fix × Fix) : Fix × Fix :=
    let z := (x.2 - inCloud x.1) / correction x.1
    (x.1 + heat x.1 * z, x.2 - z)
  let s₀ := inCloud y.T₀
  let change := (newton (newton (most (y.T₀ + y.fT) 160, s₀ + y.fq))).2 - (s₀ + y.fq)
  let overPure := if zero < y.T₀ then overLiquid y.T₀ else overIce y.T₀
  let koop := least (least half (c.e₀ * overPure / c.p) * (dec 2.583 - dec 0.0048116 * y.T₀))
    (least half (c.e₀ * overLiquid y.T₀ / c.p))
  let inClear := (humidity c.r koop + s₀) / 2
  let clear := 1 - y.a₀
  let clearHumidity := most 0 ((y.q₀ - y.a₀ * s₀) / most ε clear)
  let forms := change ≤ -lmin ∧ y.a₀ < 1 - ε ∧ y.critical * inClear ≤ clearHumidity ∧ clearHumidity < inClear
  let formingArea := least (-(clear * change) / most (2 * (inClear - clearHumidity)) ε) clear
  let whole := -(change * half * formingArea)
  let forming := most (if change < -(2 * (inClear - clearHumidity) / most ε clear)
    then least whole (-(clear * change) - inClear + y.q₀) else whole) 0
  let (new, newArea) := if forms ∧ lmin ≤ forming then (forming, formingArea) else (0, 0)
  let growing := y.a₀ * least (most (-change) 0) (most ((q - inCloud T) / correction T) 0)
  let old := if ε < y.a₀ ∧ change ≤ -lmin ∧ lmin ≤ growing then growing else 0
  let evaporation := if 0 < change ∧ 0 < l + i then least (y.a₀ * change) (l + i) else 0
  let (liquidOut, iceOut) := if lmin < l + i
    then (l / (l + i) * evaporation, (1 - l / (l + i)) * evaporation) else (0, 0)
  let share (T : Fix) : Fix := if dec 235.16 < T then 1 else 0
  let liquid := share y.T₀ * (old + new) - liquidOut
  let ice := (1 - share y.T₀) * (old + new) - iceOut
  let T₁ := T + c.Lv * liquid + c.Ls * ice
  let check := supersaturationCheck c ε (q - liquid - ice) (tidyArea (a + newArea)) T₁ true
  let excess := -check[1]!
  let liquid := liquid + share T₁ * excess
  let ice := ice + (1 - share T₁) * excess
  let area := tidyArea (a + newArea + check[2]!)
  let negativeLiquid := least (l + liquid) 0
  let negativeIce := least (i + ice) 0
  return #[(c.Lv * liquid + c.Ls * ice) / dt - c.Lv * negativeLiquid - c.Ls * negativeIce,
    -(liquid + ice) / dt + negativeLiquid + negativeIce, (area - a) / dt, liquid / dt - negativeLiquid,
    ice / dt - negativeIce, change, excess, newArea]

def levels : ℕ := 137
def columns : List ℕ := (List.range 100).map (· + 1)

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 11
  let fix (i : ℕ) := Fix.ofRat const[i]!
  let (r, e₀, Lv, Ls, s, dt, qmin) := (fix 0, fix 1, fix 2, fix 3, fix 4, const[6]!, const[7]!)
  let float (x : ℚ) := (toFloat x).abs
  let mut acts := #[0, 0, 0, 0]
  -- For `CLOUD_SATADJ` all columns together, by quantity: results, exact values and estimates.
  let mut all : Array (Array ℚ × Array ℚ × Array Float) := Array.replicate 20 (#[], #[], #[])
  for c in columns do
    let get (name : String) := d.values path name c 0 levels
    let p ← get "p"
    for (name, temperature, w, what) in [("qs", "t", (23 : Fix), "humidity"), ("qswarm", "twarm", 23, "humidity"),
        ("qscu", "t", 38, "humidity, convection")] do
      let t ← get temperature
      let want := (Array.range levels).map fun k => (satur w r e₀ (.ofRat p[k]!) (.ofRat t[k]!)).toRat
      check rows path "SATUR" what (← get name) want fun k => 300 * u * float want[k]!
    for n in [1, 2, 3, 4] do
      let tc ← get s!"tc{n}"
      let qc ← get s!"qc{n}"
      let ac ← get s!"ac{n}"
      for m in [1, 2] do
        let want := (Array.range levels).map fun k =>
          supersaturationCheck ⟨r, e₀, .ofRat p[k]!, Lv, Ls, s⟩ (dec 1e-14) (.ofRat qc[k]!) (.ofRat ac[k]!)
            (.ofRat tc[k]!) (m == 2)
        if m == 1 then
          acts := acts.modify (n - 1) (· + (want.filter fun x => x[1]!.raw != 0).size)
        for (name, i, what) in [("dT", 0, "temperature"), ("dQ", 1, "vapour"), ("dA", 2, "cloudy area"),
            ("dL", 3, "liquid"), ("dI", 4, "ice")] do
          let scale (k : ℕ) : Float := match i with
            | 0 => 3000 * float qc[k]!
            | 2 => 1
            | _ => float qc[k]!
          -- Where the exact result is zero, so must be that of the program.
          check rows path "CLOUD_SUPERSATCHECK" what (← get s!"{name}{n}{m}") (want.map fun x => x[i]!.toRat)
            (fun k => if (want[k]!)[i]!.raw == 0 then 0 else 100 * u * scale k) (limit := 1e-9)
    let q ← get "q"
    let dp ← get "dp"
    let fn (x : Array ℚ) (k : ℕ) : ℚ := x[k]!
    for n in [1, 2] do
      let e ← get s!"e{n}"
      let fixed := (Array.range levels).map (repaired qmin dt (fn q) (fn dp) (fn e))
      let want := (Array.range levels).map fun k => fixed[k]! - e[k]!
      let size := (Array.range levels).foldl (fun m k => max m (float (q[k]! / dt))) 0
      check rows path "QNEGAT" "change of the rate" (← get s!"repair{n}") want fun k => 10 * (k.toFloat + 10) * u * size
      -- `repairFlux`, one layer after the other.
      let mut flux := #[]
      let mut sum : ℚ := 0
      let mut passed := #[]
      let mut throughput : Float := 0
      for k in [0:levels] do
        sum := sum - want[k]! * dp[k]! / const[5]!
        flux := flux.push sum
        throughput := throughput + (float want[k]! + size * 1e-3) * float (dp[k]! / const[5]!)
        passed := passed.push throughput
      check rows path "QNEGAT" "flux" (← get s!"flux{n}") flux (fun k => 10 * (k.toFloat + 10) * u * passed[k]!)
        (limit := 1e-10)
    let sw ← get "sw"
    let lw ← get "lw"
    let ps := (← d.values path "ps" c 0 1)[0]!
    for n in [1, 2, 3, 4] do
      let t ← get s!"bt{n}"
      let q ← get s!"bq{n}"
      let a ← get s!"ba{n}"
      let l ← get s!"bl{n}"
      let i ← get s!"bi{n}"
      let tt ← get s!"tt{n}"
      let qt ← get s!"qt{n}"
      let at' ← get s!"at{n}"
      let sl ← get s!"sl{n}"
      let si ← get s!"si{n}"
      let w ← get s!"w{n}"
      let tv ← get s!"tv{n}"
      let qv ← get s!"qv{n}"
      let dq ← get s!"dq{n}"
      let dT ← get s!"dt{n}"
      -- The forcing and the critical relative humidity, which the definitions take as given.
      let point (k : ℕ) : Point :=
        let most := dp[k]! / dt
        let clip (m x : ℚ) := min m (max (-m) x)
        let perPressure := const[8]! / const[9]! * t[k]! / p[k]!
        let warming := perPressure * clip most w[k]! * dt + clip (most * perPressure) (sw[k]! + lw[k]!) * dt
          + dT[k]! * dt * const[5]! / dp[k]! + tv[k]! * dt
        let sigma := p[k]! / ps
        { T₀ := .ofRat t[k]!, q₀ := .ofRat q[k]!, a₀ := .ofRat a[k]!, l₀ := .ofRat l[k]!, i₀ := .ofRat i[k]!
          T' := .ofRat tt[k]!, q' := .ofRat qt[k]!, a' := .ofRat at'[k]!, l' := .ofRat sl[k]!, i' := .ofRat si[k]!
          fT := .ofRat warming, fq := .ofRat (dq[k]! * dt * const[5]! / dp[k]! + qv[k]! * dt)
          critical := .ofRat (if 0.8 < sigma then 0.8 + 0.2 * ((sigma - 0.8) / 0.2) ^ 2 else 0.8) }
      let active (k : ℕ) : Bool := const[10]! ≤ k + 1
      let want := (Array.range levels).map fun k => if active k
        then saturationAdjustment ⟨r, e₀, .ofRat p[k]!, Lv, Ls, s⟩ (point k) (.ofRat dt) else Array.replicate 8 0
      -- Where the humidity at saturation changes little, the relative rounding error of this change is large, and with it
      -- that of the area of new cloud.
      let gain (k : ℕ) : Float :=
        let change : Fix := (want[k]!)[5]!
        if (want[k]!)[7]!.raw == 0 then 1 else 1 + 2 * float q[k]! / change.float.abs
      for (name, j) in [("rT", 0), ("rQ", 1), ("rA", 2), ("rL", 3), ("rI", 4)] do
        let estimate (k : ℕ) : Float :=
          let water := float q[k]! + float l[k]! + float i[k]!
          let amount := water * (if (want[k]!)[6]!.raw == 0 then 1 else gain k)
          let input := float l[k]! + float i[k]! + float (dt * sl[k]!) + float (dt * si[k]!)
          let cloud := 200 * u * amount / toFloat dt + 10 * u * input
          if !active k then 0 else match j with
            | 0 => 3000 * cloud
            | 2 => 200 * u * gain k / toFloat dt
            | _ => cloud
        let got ← get s!"{name}{n}"
        all := all.modify (5 * (n - 1) + j) fun (x, y, z) =>
          (x ++ got, y ++ want.map (·[j]!.toRat), z ++ (Array.range levels).map estimate)
  for n in [0, 1, 2, 3] do
    for (j, what) in [(0, "temperature"), (1, "vapour"), (2, "cloudy area"), (3, "liquid"), (4, "ice")] do
      let (got, want, estimates) := all[5 * n + j]!
      check rows path "CLOUD_SATADJ" what got want (fun k => estimates[k]!) (limit := 1e-6)
  IO.println s!"The check for supersaturation acts at {acts[0]!} points of the state in the data, \
    {acts[1]!} of the warmer and moister one, {acts[2]!} of the moister one, and {acts[3]!} of the one for the limits, of \
    {levels * columns.length} each.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

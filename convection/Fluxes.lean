import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison
import Bjerknes.Physics.ConvectiveFluxes
import Bjerknes.Physics.ConvectivePrecipitation

/-!
# Compare the fluxes and the precipitation of the convection scheme in OpenIFS with their definitions

Usage: `lake env lean --run convection/Fluxes.lean FILE.out...`, for files written by `fluxes.F90`.

The definitions in `ConvectiveFluxes.lean` and `ConvectivePrecipitation.lean` are evaluated with fractions, which are
rounded to 200 binary digits after the point from layer to layer. What these files leave open is written here: which
layers each formula applies to, the detrainment rate of the downdraught, the humidity at saturation where snow melts,
and the changes of `PDMFUP`, `PDMFDP` and `PDPMEL` where nothing is left. The formulas
with exponential functions are repeated, as in `Bjerknes/Numeric/CloudFormulas.lean`.

The estimates follow the rounding errors through the layers, as multiples of the relative rounding error `u`. They are
chosen to be safe, and are not proved.
-/

open Bjerknes.Physics Bjerknes.Numeric

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)
def zeroC : ℚ := 273.16

def cut (x : ℚ) : ℚ := (Fix.ofRat x).toRat
def float (x : ℚ) : Float := (toFloat x).abs

/-- `FOEALFCU` and `FOEEWMCU`. -/
def liquid (T : ℚ) : ℚ := (liquidPart (dec 38) (dec T)).toRat
def saturation (e₀ T : ℚ) : ℚ := e₀ * (overMixed (dec 38) (dec T)).toRat

/-- `evaporationRate`, which cannot be evaluated without rounding. -/
def rate (g c qs q p pg t dp : ℚ) : ℚ :=
  let y := Fix.sqrt (dec (p / pg)) / dec 0.00509 * dec (t / c)
  (0.000544 : ℚ) / g * max 0 (qs - q) * c * (Fix.exp (dec 0.5777 * Fix.log y)).toRat * dp

/-- The error of a flux after `settle`, from the value `raw` before and `y` after it, whose error is `δ`, or `both` if
the other flux can make up for it. A flux that is negative by more than its error becomes zero on both sides. -/
def after (lost : Bool) (raw y : ℚ) (δ both : Float) : Float :=
  if lost || raw < 0 && float raw > δ then 0 else if y != raw then both else δ

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 7
  let (cp, lv, ls, lf, g, dt) := (const[0]!, const[1]!, const[2]!, const[3]!, const[4]!, const[5]!)
  let e₀ := (611.21 : ℚ) * (const[6]! : ℚ)
  let mut (scaled, ended, nothing, melting, mixed) := (0, 0, 0, 0, 0)
  -- How often the program takes the melting back: in the first loop, and at the two places of the second.
  let mut (undone₁, undone₂, undone₃) := (0, 0, 0)
  for c in columns do
    let get (name : String) := d.values path name c 0 layers
    let fail (m : String) : IO Unit := throw (.userError s!"{path}: column {c}: {m}")
    let info ← d.values path "column" c 0 5
    let int (i : ℕ) : ℕ := info[i]!.num.toNat
    let ph ← d.values path "ph" c 0 (layers + 1)
    let gh ← d.values path "geoh" c 0 (layers + 1)
    let (p, t, q, qs₀) := (← get "p", ← get "t", ← get "q", ← get "qs")
    let (th, qh, lrain, mfude) := (← get "th", ← get "qh", ← get "lrain", ← get "mfude")
    let (up₀, dry₀, moist₀, water₀) := (← get "mfu0", ← get "mfus0", ← get "mfuq0", ← get "mful0")
    let (down₀, dryD₀, moistD₀, lossD₀) := (← get "mfd0", ← get "mfds0", ← get "mfdq0", ← get "mfdde0")
    let (glac₀, formed₀, taken₀) := (← get "glac0", ← get "dmfup0", ← get "dmfdp0")
    let flux (name : String) := d.values path name c 0 (layers + 1)
    let hasDown := int 0 != 0 && int 2 != 0 && int 2 ≥ int 0
    unless (← d.values path "after" c 0 3) ==
        #[if int 0 == 0 then 0 else (int 3 : ℚ), if hasDown then 1 else 0, 2] do
      fail "KTYPE, LDDRAF or KTOPM2 is wrong"
    if int 0 == 0 then
      -- Without convection all fluxes are zero, except at the first level, which the routine does not touch.
      for name in ["mfu", "mfus", "mfuq", "mful", "mfd", "mfds", "mfdq", "melt", "rain", "snow", "glac"] do
        unless (← get name).toList.drop 1 |>.all (· == 0) do fail s!"{name} is not zero without convection"
      -- What is given for layers is zero down to the last layer but one.
      for name in ["dmfup", "dmfdp", "plude", "liquid", "ice"] do
        unless (← get name).pop.all (· == 0) do fail s!"{name} is not zero without convection"
      unless (← d.values path "formed" c 0 1) == #[0] do fail "PRAIN is not zero without convection"
      unless (← get "mfdde") == lossD₀ && (← get "qs1") == qs₀ do fail "PMFDDE_RATE or PQSEN has changed"
      unless (← flux "flxr").all (· == 0) && (← flux "flxs").all (· == 0) do fail "precipitation without convection"
      continue
    -- Indices count from 0: level `k` is the upper boundary of layer `k`.
    let (top, base, kind) := (int 0 - 1, int 1 - 1, int 3)
    let pg := ph[layers]!
    let e := if kind == 3 then 2 else 1
    let start := int 2 - 1
    let inDown (k : ℕ) : Bool := hasDown && k ≥ start
    let tab (f : ℕ → ℚ) : Array ℚ := (Array.range layers).map f
    -- Section 1. Above the cloud everything is zero; the routine leaves the first level alone.
    let out (x₀ : Array ℚ) (on : ℕ → Bool) (x : ℕ → ℚ) : Array ℚ :=
      tab fun k => if k == 0 then x₀[0]! else if on k then x k else 0
    let inUp (k : ℕ) : Bool := k ≥ top
    let static (k : ℕ) : ℚ := cp * th[k]! + gh[k]!
    let up₁ := out up₀ inUp (up₀[·]!)
    let dry₁ := out dry₀ inUp fun k => excess dry₀[k]! up₀[k]! (static k)
    let moist₁ := out moist₀ inUp fun k => excess moist₀[k]! up₀[k]! qh[k]!
    let water₁ := out water₀ inUp (water₀[·]!)
    let down₁ := out down₀ inDown (down₀[·]!)
    let dryD₁ := out dryD₀ inDown fun k => excess dryD₀[k]! down₀[k]! (static k)
    let moistD₁ := out moistD₀ inDown fun k => excess moistD₀[k]! down₀[k]! qh[k]!
    -- Section 1.5: below the cloud base.
    let L := liquid th[base]! * lv + (1 - liquid th[base]!) * ls
    let below (x₁ : Array ℚ) (x : ℚ) := tab fun k => if k ≤ base then x₁[k]! else x * toGround e pg ph[base]! ph[k]!
    let up := below up₁ up₁[base]!
    let dry := below dry₁ (dryAtBase L dry₁[base]! water₁[base]!)
    let moist := below moist₁ (vapourAtBase moist₁[base]! water₁[base]!)
    let water := below water₁ 0
    let last := ((List.range layers).filter fun k =>
      inDown k && down₀[k]! < 0 && k + 1 < layers && down₀[k + 1]! == 0).getLastD (layers - 1)
    let extend := hasDown && last == base + 1 && last + 1 < layers
    if extend then ended := ended + 1
    let belowD (x₁ : Array ℚ) := tab fun k =>
      if extend && k > last then x₁[last]! * toGround e pg ph[last]! ph[k]! else x₁[k]!
    let (down₂, dryD₂, moistD₂) := (belowD down₁, belowD dryD₁, belowD moistD₁)
    let lossD₂ := tab fun k =>
      if hasDown && last + 1 < layers && (k == last + 1 || extend && k > last) then
        down₂[k]! - down₂[k - 1]! else lossD₀[k]!
    -- The program looks for the scaling from the level above the downdraught on.
    let s := if hasDown then downScale 0.98 1e-15 (fun k => up[k + 1]!) (fun k => down₂[k + 1]!) (layers - 1) else 1
    if s < 1 then scaled := scaled + 1
    let scale (x : Array ℚ) := tab fun k => if k ≥ 1 && k + 1 ≥ start then s * x[k]! else x[k]!
    let (down, dryD, moistD, lossD) := (scale down₂, scale dryD₂, scale moistD₂, scale lossD₂)
    -- What evaporates into the downdraught in a layer counts if the downdraught passes its lower boundary.
    let taken := scale (tab fun k => if k + 1 < layers && !(k + 1 ≥ top && inDown (k + 1)) then 0 else taken₀[k]!)
    let formed := tab fun k => if k + 1 < top then 0 else formed₀[k]!
    let few (x : Array ℚ) (k : ℕ) := 40 * u * float x[k]!
    -- For the precipitation, most of which can evaporate, so that the rest has a larger relative error.
    let loose := 1e-10
    let compare (name text : String) (want : Array ℚ) (est : ℕ → Float) (limit : Float := estimateLimit) := do
      check rows path "CUFLXN" text (← get name) want est limit
    let atUp (k : ℕ) := min k base
    let atDown (k : ℕ) := if extend then min k last else k
    let big (m x env l : ℕ → ℚ) (k : ℕ) : Float :=
      if m k == 0 then 0 else 12 * u * (float (x k) + float (m k) * float (env k) + float (l k))
    compare "mfu" "mass flux of the updraught" up (few up)
    compare "mfus" "dry static energy, updraught" dry (fun k =>
      big (up₁[·]!) (dry₀[·]!) static (fun k => if k == base then ls * water₁[k]! else 0) (atUp k))
    compare "mfuq" "vapour, updraught" moist fun k => big (up₁[·]!) (moist₀[·]!) (qh[·]!) (water₁[·]!) (atUp k)
    compare "mful" "cloud water, updraught" water (few water)
    compare "mfd" "mass flux of the downdraught" down (few down)
    compare "mfds" "dry static energy, downdraught" dryD (fun k =>
      float s * big (down₁[·]!) (dryD₀[·]!) static (fun _ => 0) (atDown k))
    compare "mfdq" "vapour, downdraught" moistD fun k =>
      float s * big (down₁[·]!) (moistD₀[·]!) (qh[·]!) (fun _ => 0) (atDown k)
    compare "mfdde" "detrainment of the downdraught" lossD fun k =>
      few lossD k + if k == 0 then 0 else few down k + few down (k - 1)
    -- Section 2, first loop.
    let dp (k : ℕ) : ℚ := ph[k + 1]! - ph[k]!
    let zeros := tab fun _ => 0
    let mut (r, sn) := (zeros.push 0, zeros.push 0)
    let none := Array.replicate layers (0.0 : Float)
    let mut (er, es) := (none.push 0, none.push 0)
    let mut (rain, snow, melt, qs, take) := (zeros, zeros, zeros, qs₀, taken)
    let mut glac := out glac₀ inUp fun k => up₀[k]! * glac₀[k]!
    let mut (eRain, eSnow, eMelt, eQs, eTake) := (none, none, none, none, none)
    for k in [max 1 (top - 1) : layers] do
      let tw := wetBulb t[k]! p[k]! qs₀[k]! q[k]!
      let x := tw - zeroC
      let δx := 8 * u * (float t[k]! + float qs₀[k]! * (1400 + 41 * float (t[k]! - 275)))
      let f := cp / (lf * g * 11880) * dp k
      let m := cut (snowMelt f sn[k]! x)
      let all := m == sn[k]!
      let δm := if m == 0 then 0 else if all then es[k]! else 8 * u * float m + float (f * (1 + x)) * δx
      if m != 0 then
        melting := melting + 1
        let T := tw - m / (f * (1 + x / 2))
        qs := qs.set! k (cut (saturation e₀ T / p[k]!))
        eQs := eQs.set! k (float qs[k]! * (200 * u + 0.1 * (2 * δx + δm / float f)))
      let w := liquid tw
      let n := formed[k]! + taken[k]!
      let α := if t[k]! ≤ zeroC then 0 else w
      glac := glac.set! k (freezing (t[k]! ≤ zeroC) glac[k]! w taken[k]!)
      if 0 < α && α < 1 then mixed := mixed + 1
      let δn := (20 * u + 0.1 * δx) * (float formed[k]! + float taken[k]!)
      let hand := if k ≤ base then lrain[k + 1]! * mfude[k]! else 0
      let h := handed α hand n m
      rain := rain.set! k h.1; snow := snow.set! k h.2
      let δh := δn + 20 * u * float hand
      eRain := eRain.set! k (if h.1 == 0 && (α == 0 || n ≤ 0 || hand == 0) then 0 else δh)
      eSnow := eSnow.set! k (if h.2 == 0 && (α == 1 || n ≤ 0 || hand == 0) then 0 else δh + δm)
      let y := inCloud α hand n m (r[k]!, sn[k]!)
      let raw := (r[k]! + α * n + m - h.1, sn[k]! + (1 - α) * n - m - h.2)
      let δ := 8 * u * (float r[k]! + float sn[k]!) + 2 * δn + 20 * u * float hand
      -- Without any from above or from melting, and if the updraught hands over all that forms, there is exactly none.
      let absent (x raw : ℚ) (δx : Float) : Bool := x == 0 && raw == 0 && δx == 0 && m == 0
      let δr := if absent r[k]! raw.1 er[k]! then 0 else er[k]! + δm + δ
      let δs := if absent sn[k]! raw.2 es[k]! then 0 else (if all then 0 else es[k]! + δm) + δm + δ
      if raw.1 + raw.2 < 0 then
        nothing := nothing + 1
        if m != 0 then undone₁ := undone₁ + 1
        take := take.set! k (-(r[k]! + sn[k]! + formed[k]!))
        eTake := eTake.set! k (er[k]! + es[k]! + δ)
      else
        melt := melt.set! k m; eMelt := eMelt.set! k δm
      let lost := raw.1 + raw.2 < 0
      r := r.set! (k + 1) (cut y.1); sn := sn.set! (k + 1) (cut y.2)
      er := er.set! (k + 1) (if α == 0 && y.1 == 0 then 0 else after lost raw.1 y.1 δr (δr + δs))
      es := es.set! (k + 1) (after lost raw.2 y.2 δs (δr + δs))
    -- Second loop, from the cloud base down.
    let humid (k : ℕ) := q[k]! / qs[k]!
    -- `0.6` is a single-precision number in the program.
    let area : ℚ := rainArea (kind == 1) 0.05 (5033165 / 8388608) ((humid base + humid top) / 2)
    let stop : ℚ := humidityLimit (int 4 == 1) (kind == 1)
    -- The relative error of the area, 40 times that of the humidity, unless the area is fixed.
    let spread := if kind == 1 then 0 else
      1000 * u + 40 * (eQs[base]! / float qs[base]! + eQs[top]! / float qs[top]!)
    let mut change := formed
    let mut eChange := none
    for k in [base : layers] do
      let total := r[k]! + sn[k]!
      let δt := er[k]! + es[k]!
      if total ≤ 1e-12 then
        nothing := nothing + 1
        if melt[k]! != 0 then undone₂ := undone₂ + 1
        r := r.set! (k + 1) 0; sn := sn.set! (k + 1) 0; er := er.set! (k + 1) 0; es := es.set! (k + 1) 0
        take := take.set! k 0; melt := melt.set! k 0; eTake := eTake.set! k 0; eMelt := eMelt.set! k 0
        continue
      let v := take[k]!
      let α := if t[k]! < zeroC then 0 else liquid t[k]!
      let fast := cut (rate g area qs[k]! q[k]! ph[k]! pg total (dp k))
      let limit := area * max 0 (stop * qs[k]! - q[k]!) * (3 / (g * dt) * dp k)
      let loss := rainLoss fast limit total
      let y := belowCloud 1e-12 α fast limit v melt[k]! (r[k]!, sn[k]!)
      let share := loss / total
      let raw := (r[k]! + α * v + melt[k]! - share * r[k]!, sn[k]! + (1 - α) * v - melt[k]! - share * sn[k]!)
      -- The differences `qs - q` cancel, and so does the humidity in the area.
      -- Only the smaller of the rate and the limit matters.
      let size := (if fast ≤ limit * 1.001 then float (fast / max 1e-30 (qs[k]! - q[k]!)) else 0) +
        if limit ≤ fast * 1.001 then float (area * (3 / (g * dt) * dp k)) else 0
      let δl := if loss == 0 then 0 else
        size * (20 * u * float (qs[k]! + q[k]!) + eQs[k]!) +
          (50 * u + spread) * float loss
      let δ := 8 * u * float total + 20 * u * float v + eTake[k]! + δl
      let lost := raw.1 + raw.2 < 0
      -- The share that evaporates changes by at most `share * δt / total`: the loss grows more slowly than `total`.
      let part (x : ℚ) (δx : Float) := δx * float (1 - share) + float (x / total * share) * δt + eMelt[k]! + δ
      -- Without any rain or snow from above, and with none added, there is exactly none.
      let absent (x : ℚ) (δx : Float) (w : ℚ) : Bool := x == 0 && δx == 0 && w * v == 0 && melt[k]! == 0
      let δr := if absent r[k]! er[k]! α then 0 else part r[k]! er[k]!
      let δs := if absent sn[k]! es[k]! (1 - α) then 0 else part sn[k]! es[k]!
      change := change.set! k (change[k]! - loss - if lost then raw.1 + raw.2 else 0)
      -- If nothing is left, this is minus what came from above and what the downdraught took up.
      eChange := eChange.set! k ((if lost then δt + δ - δl else δl + float share * δt) +
        -- If just nothing is left, rounding decides whether the program corrects.
        if float (raw.1 + raw.2) ≤ δr + δs then δr + δs else 0)
      if lost then
        nothing := nothing + 1
        if melt[k]! != 0 then undone₃ := undone₃ + 1
        melt := melt.set! k 0; eMelt := eMelt.set! k 0
      r := r.set! (k + 1) (cut y.1); sn := sn.set! (k + 1) (cut y.2)
      er := er.set! (k + 1) (after lost raw.1 y.1 δr (δr + δs))
      es := es.set! (k + 1) (after lost raw.2 y.2 δs (δr + δs))
    check rows path "CUFLXN" "rain" (← flux "flxr") r (er[·]!) loose
    check rows path "CUFLXN" "snow" (← flux "flxs") sn (es[·]!) loose
    compare "rain" "rain handed over" rain (eRain[·]!) loose
    compare "snow" "snow handed over" snow (eSnow[·]!) loose
    compare "melt" "melting" melt (eMelt[·]!) loose
    compare "glac" "freezing" glac fun k => 40 * u * (float glac₀[k]! * float up₀[k]! + float taken[k]!) * (1 + 1)
      + 0.1 * 8 * u * (float t[k]! + float qs₀[k]! * (1400 + 41 * float (t[k]! - 275))) * float taken[k]!
    compare "dmfup" "`PDMFUP`" change (fun k => eChange[k]! + few change k) loose
    compare "dmfdp" "`PDMFDP`" take (fun k => eTake[k]! + few take k) loose
    compare "qs1" "saturation humidity" qs (eQs[·]!) loose
    let sum := (List.range layers).foldl (fun a k => if k ≥ 1 && k + 1 ≥ top then a + formed[k]! else a) 0
    check rows path "CUFLXN" "`PRAIN`" (← d.values path "formed" c 0 1) #[sum] fun _ => 80 * u * float sum
    for (name, k₀) in [("plude", 1), ("liquid", 1), ("ice", 1)] do
      let (a, b) := (← get (name ++ "0"), ← get name)
      unless (List.range layers).all fun k => b[k]! == if k + k₀ < top then 0 else a[k]! do
        fail s!"{name} is wrong"
  IO.println s!"The downdraught is scaled in {scaled} columns and continued to the ground in {ended}. Snow melts in \
    {melting} layers of the first loop, and {mixed} have a liquid part between 0 and 1. In {nothing} layers of the two \
    loops no precipitation is left. The program takes the melting back {undone₁} times in the first loop, {undone₂} \
    times because next to nothing falls, and {undone₃} times because evaporation leaves nothing.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

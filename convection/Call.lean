import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the input and output of the convection scheme of OpenIFS with their definition

Usage: `lake env lean --run convection/Call.lean FILE.out...`, for files written by `call.F90`.

The formulas of `ConvectionOutput.lean` and `Saturation.lean` are repeated with 200 binary digits after the point.
Nothing proves that this is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are
not proved.

What `CUMASTRN` returns is taken from the Fortran as exact. The program computes the temperature, humidity, wind and
humidity at saturation that `CUCALLN` gives it, and what `CUCALLN` and `CUCCDIA` make of its results.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- The humidity at saturation, with the mix of liquid and ice down to -38 °C. -/
def saturated (e₀ r p T : Approx) : Approx :=
  let w := liquid T
  let part (a b : ℚ) := exp (lit a * (T - lit 273.16) / (T - lit b))
  let s := min (exact (1 / 2)) (e₀ * (w * part 17.502 32.19 + (1 - w) * part 22.587 (-0.7)) / p)
  s / (1 - r * s)

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let x := (← d.values path "const" 0 0 7).map exact
  let (cp, r, g, Lv, Ls, least) := (x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[6]!)
  let start := (← d.values path "const" 0 0 7)[5]!.num.toNat
  let e₀ := lit 611.21 / (1 + r)
  let mut (raised, clouds, more, losing, free) := (0, 0, 0, 0, 0)
  let mut (largest, rainGround) := ((0 : Float), (0 : Float))
  for run in [0, 1, 2, 3] do
    let y ← d.values path "step" run 0 3
    let (dt, step, every) := (exact y[0]!, y[1]!.num.toNat, y[2]!.num.toNat)
    for i in List.range 40 do
      let col := 40 * run + i + 1
      let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
      let one (name : String) := return exact (← d.values path name col 0 1)[0]!
      let int (name : String) := return (← d.values path name col 0 1)[0]!.num.toNat
      let test (routine text name : String) (w : Array Approx) : IO Unit := do
        check rows path routine text (← d.values path name col 0 w.size) (w.map (·.val.toRat)) fun k => 2 * w[k]!.err
      let all (f : ℕ → Approx) := (Array.range layers).map f
      let (ph, p) := (← get "ph" (layers + 1), ← get "p")
      -- What `CUMASTRN` gets. Here index 0 is the highest layer.
      let (ct, cq, cu, cv) := (← get "ct", ← get "cq", ← get "cu", ← get "cv")
      let now (old rate : Array Approx) := all fun k => old[k]! + rate[k]! * dt
      let t := now (← get "t0") ct
      let q₀ := now (← get "q0") cq
      let q := q₀.map fun a => max least a
      raised := raised + (q₀.filter (· < least)).size
      test "CUCALLN" "temperature" "t" t
      test "CUCALLN" "humidity" "q" q
      test "CUCALLN" "wind, `ZUP1`" "u" (now (← get "u0") cu)
      test "CUCALLN" "wind, `ZVP1`" "v" (now (← get "v0") cv)
      test "CUCALLN" "humidity at saturation" "qs" <| all fun k =>
        if start ≤ k + 1 then saturated e₀ r p[k]! t[k]! else q[k]!
      -- The rates of change.
      let less (a b : Array Approx) := all fun k => a[k]! - b[k]!
      let (dT, dq) := (less (← get "tent") ct, less (← get "tenq") cq)
      let (du, dv) := (less (← get "tenu") cu, less (← get "tenv") cv)
      test "CUCALLN" "rate of change, temperature" "lt" dT
      test "CUCALLN" "rate of change, humidity" "lq" dq
      test "CUCALLN" "rate of change, wind `U`" "lu" du
      test "CUCALLN" "rate of change, wind `V`" "lv" dv
      -- The fluxes.
      let sums (f : ℕ → Approx) : Array Approx :=
        (List.range layers).foldl (fun a k => a.push (a[k]! + f k)) #[(0 : Approx)]
      let change (z : Array Approx) := sums fun k => -(z[k]! * ((ph[k + 1]! - ph[k]!) / g))
      let (rain, snow) := (← get "flxr" (layers + 1), ← get "flxs" (layers + 1))
      let (l, ice) := (← get "liquid", ← get "ice")
      let (L, I) := (sums (l[·]!), sums (ice[·]!))
      -- At the top the program sets the fluxes to zero.
      let levels (f : ℕ → Approx) := (Array.range (layers + 1)).map fun k => if k == 0 then 0 else f k
      let (Q, H) := (change dq, change (dT.map (cp * ·)))
      let vapour := levels fun k => Q[k]! - rain[k]! - snow[k]! - L[k]! - I[k]!
      test "CUCALLN" "vapour flux" "difcq" vapour
      let energy := levels fun k => H[k]! + Lv * rain[k]! + Ls * snow[k]! + Lv * L[k]! + Ls * I[k]!
      test "CUCALLN" "flux of dry static energy" "difcs" energy
      test "CUCALLN" "heat flux of the rain" "fhpcl" (levels fun k => -rain[k]! * Lv)
      test "CUCALLN" "heat flux of the snow" "fhpcn" (levels fun k => -snow[k]! * Ls)
      test "CUCALLN" "stress, `PSTRCU`" "strcu" (change du)
      test "CUCALLN" "stress, `PSTRCV`" "strcv" (change dv)
      test "CUCALLN" "liquid handed over" "fcqlf" L
      test "CUCALLN" "ice handed over" "fcqif" I
      -- The budgets at the ground, where the pressure for the fluxes is that of the scheme.
      if run < 2 then
        let (r₁, s₁, given) := (← get "rains", ← get "snows", ← get "plude")
        let float (a : Approx) := toFloat a.val.toRat
        let ends (f : ℕ → Approx) := (sums f)[layers]!
        let agree (text : String) (a b : Approx) (scale : Float) : IO Unit :=
          unless (float a - float b).abs ≤ 1e-15 * scale do
            throw (.userError s!"{path}: column {col}: {text} at the ground: {float a}, not {float b}")
        let lost := ends fun k => given[k]! - l[k]! - ice[k]!
        if lit 1e-15 < lost then losing := losing + 1
        agree "vapour" vapour[layers]! (ends (fun k => r₁[k]! + s₁[k]!) + lost) 1
        -- Without ice: the heat from friction, and the latent heat of the water that is lost.
        if snow.all (· ≤ 0) && ice.all (· ≤ 0) && s₁.all (· ≤ 0) && (← int "cum") == 1 then
          free := free + 1
          agree "energy" (energy[layers]! + Lv * vapour[layers]!) (Lv * lost - (← one "vdis")) (float Lv)
        let v := float vapour[layers]!
        if largest < v then (largest, rainGround) := (v, float (rain[layers]! + snow[layers]!))
      -- What the radiation gets.
      let (amount, top, base) := (← one "arprc0", ← int "topc0", ← int "basec0")
      let found := (← int "cum") == 1
      let (amount, top, base) ← if !found || every ≠ 1 && (step + 1) % every == 0 then pure (amount, top, base) else do
        let (b, k) := (← int "base", ← int "top")
        let (qu, lu) := (← get "qu", ← get "lup")
        let (q', P) := (qu[b - 1]!, ← one "rain")
        let condensed := (← get "mfu")[b - 1]! * max (q' + lu[b - 1]! - qu[k - 1]!) (q' * lit 0.05)
        clouds := clouds + 1
        if P < condensed then more := more + 1
        let new := max condensed P
        if every == 1 then pure (new, k, b) else
          let m := Nat.min top k
          pure (amount + new * (1 / exact (every - 1)), if m == 1 then k else m, Nat.max base b)
      test "CUCCDIA" "precipitation" "arprc" #[amount]
      unless (← int "topc") == top && (← int "basec") == base do
        throw (.userError s!"{path}: column {col}: another top or base of the cloud")
  IO.println s!"In {raised} layers the program raises the humidity to its least value. In {clouds} columns `CUCCDIA` \
    changes what it keeps, and in {more} of these more vapour condenses than precipitation falls. In the first \
    two runs the largest flux of vapour at the ground is {short (86400 * largest)} mm per day, where \
    {short (86400 * rainGround)} mm per day of precipitation fall. In {losing} columns of these runs a part of it is \
    water that the correction against negative humidity loses, and {free} columns have convection without ice.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

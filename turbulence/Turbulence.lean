import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the mixing of the wind in OpenIFS with its definition

Usage: `lake env lean --run turbulence/Turbulence.lean FILE.out...`, for files written by `driver.F90`.

The formulas of `WindDiffusion.lean` are repeated with 200 binary digits after the point. Nothing proves that this is
correct. The estimates of the rounding errors are those of `RunningError.lean`. They are not proved.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- The solution of a tridiagonal system by elimination from the top down. -/
def solve (sub diag sup y : ℕ → Approx) : Array Approx := Id.run do
  let mut (pivots, values) := (#[diag 0], #[y 0 / diag 0])
  for k in List.range' 1 (layers - 1) do
    let pivot := diag k - sub k * (sup (k - 1) / pivots[k - 1]!)
    values := values.push ((y k - sub k * values[k - 1]!) / pivot)
    pivots := pivots.push pivot
  let mut x := values
  for i in List.range' 1 (layers - 1) do
    let k := layers - 1 - i
    x := x.set! k (values[k]! - sup k / pivots[k]! * x[k + 1]!)
  return x

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let g := exact (← d.values path "const" 0 0 1)[0]!
  let mut (cooled, worst) := (0, (0 : Float))
  for run in [0, 1, 2, 3] do
    let dt := exact (← d.values path "step" run 0 1)[0]!
    let s := lit 1.5 * dt
    for i in List.range 40 do
      let col := 40 * run + i + 1
      let get (name : String) (size : ℕ := layers) := return (← d.values path name col 0 size).map exact
      let test (routine text name : String) (w : Array Approx) : IO Unit := do
        -- The energies are differences of almost equal squares, and the stresses are sums of numbers of both signs, so
        -- their rounding errors are larger than the usual limit allows.
        check rows path routine text (← d.values path name col 0 w.size) (w.map (·.val.toRat)) (fun k => 2 * w[k]!.err)
          (limit := 1e-9)
      let all (f : ℕ → Approx) := (Array.range layers).map f
      let ph ← get "ph" (layers + 1)
      let (mix, hills, mountains) := (← get "cf", ← get "tofd", ← get "soc")
      let dp (k : ℕ) := ph[k + 1]! - ph[k]!
      let r (k : ℕ) := g * s / dp k
      let sub (k : ℕ) := if k == 0 then 0 else -mix[k - 1]! * r k
      let sup (k : ℕ) := if k + 1 < layers then -mix[k]! * r k else 0
      let diag (k : ℕ) := 1 + ((if k == 0 then 0 else mix[k - 1]!) + mix[k]!) * r k + (hills[k]! + mountains[k]!) * s
      -- The sum from the top down to each level, and the same as a downward flux.
      let sums (f : ℕ → Approx) : Array Approx :=
        (List.range layers).foldl (fun a k => a.push (a[k]! + f k)) #[(0 : Approx)]
      let flux (x : Array Approx) := sums fun k => -(x[k]! * (dp k / g))
      let mut (mixed, lifted) := (all fun _ => 0, all fun _ => 0)
      for (c, before, push, old, ground) in
          [("u", "vom", "soteu", "um", "ucurr"), ("v", "vol", "sotev", "vm", "vcurr")] do
        let (before, push, old) := (← get before, ← get push, ← get old)
        let ground := exact (← d.values path ground col 0 1)[0]!
        let y (k : ℕ) := old[k]! + s * (before[k]! + push[k]!) + (if k + 1 < layers then 0 else mix[k]! * r k * ground)
        let x := solve sub diag sup y
        let friction := all fun k => -(x[k]! * hills[k]!)
        let wave := all fun k => push[k]! - x[k]! * mountains[k]!
        let turb := all fun k => (x[k]! - old[k]!) / s - before[k]! - wave[k]!
        let name := c.toUpper
        test "VDFDIFM" s!"wind for the longer step, `{name}`" (c ++ "dif") x
        test "VDFDIFM" s!"rate from small hills, `{name}`" s!"d{c}tofd" friction
        test "VDFDIFM" s!"rate from mountains, `{name}`" s!"d{c}so" wave
        test "VDFDIFM" s!"rate from mixing and small hills, `{name}`" s!"d{c}vdf" turb
        let u₁ := all fun k => old[k]! + before[k]! * dt
        let u₂ := all fun k => u₁[k]! + turb[k]! * dt
        let u₃ := all fun k => u₂[k]! + wave[k]! * dt
        let half := exact (1 / 2)
        mixed := all fun k => mixed[k]! + half * (u₁[k]! - u₂[k]!) * (u₁[k]! + u₂[k]!)
        -- Without mountains the two winds are the same, without rounding.
        lifted := all fun k =>
          if wave[k]!.val.toRat = 0 then lifted[k]! else lifted[k]! + half * (u₂[k]! - u₃[k]!) * (u₂[k]! + u₃[k]!)
        test "VDFINCR" s!"rate of change, `{name}`" (if c == "u" then "vom1" else "vol1") <|
          all fun k => before[k]! + turb[k]! + wave[k]!
        test "VDFINCR" s!"stress from mixing and small hills, `{name}`" ("str" ++ c) (flux turb)
        test "VDFINCR" s!"stress from mountains, `{name}`" ("so" ++ c) (flux wave)
        test "VDFINCR" s!"stress from small hills, `{name}`" ("tofd" ++ c) (flux friction)
        test "VDFINCR" s!"stress from small hills at the ground, `{name}`" ("tof" ++ c) #[(flux friction)[layers]!]
      let (slge, slgevdf, qte, qtevdf) := (← get "slge", ← get "slgevdf", ← get "qte", ← get "qtevdf")
      test "VDFINCR" "energy that mountains take" "disgw" lifted
      test "VDFINCR" "rate of static energy without heat" "slgewodis" (all fun k => slge[k]! + slgevdf[k]!)
      test "VDFINCR" "rate of static energy" "slge1" <|
        all fun k => slge[k]! + slgevdf[k]! + (mixed[k]! + lifted[k]!) * (1 / dt)
      test "VDFINCR" "rate of water" "qte1" (all fun k => qte[k]! + qtevdf[k]!)
      let total (x : Array Approx) := (sums fun k => x[k]! * dp k)[layers]! * (1 / (g * dt))
      test "VDFINCR" "heat in the column from mixing" "vdis" #[total mixed]
      test "VDFINCR" "heat in the column from mountains" "vdisg" #[total lifted]
      let heat := toFloat (total mixed).val.toRat
      if heat < 0 then cooled := cooled + 1
      worst := Min.min worst heat
  IO.println s!"In {cooled} columns mixing and the small hills take heat from the column, at most \
    {short (-worst)} W/m².\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

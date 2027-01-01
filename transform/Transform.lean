import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.FixedPoint

/-!
# Compare the spectral transform library of OpenIFS with the definitions

Usage: `lake env lean --run transform/Transform.lean FILE.out...`, for files written by `driver.F90`.

The definitions in `Bjerknes/Spectral` contain square roots, cosines and zeros of polynomials, so they cannot be
evaluated without rounding. This program follows their formulas with 200 binary digits after the point
(`Bjerknes/Numeric/FixedPoint.lean`), on exactly the numbers that the Fortran read. It is an ordinary program: nothing
proves that it evaluates the definitions.

The estimates add up the rounding errors that we expect in double precision. They are not proved.
-/

open Bjerknes.Numeric

/-! ### The comparison -/

/-- Fields are sums of hundreds of terms, so their estimates may be larger than usual. Real errors are far smaller. -/
def limit : Float := 1e-10

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let one (name : String) : IO Nat := return (← d.values path name 0 0 1)[0]!.num.toNat
  let N ← one "truncation"
  let K ← one "rows"
  let L := 2 * K
  let fix (x : Nat) : Float := x.toFloat

  let t := Transform.make N K
  let μ := t.μ
  -- These are all the zeros: there are `K` different ones, and a polynomial of degree `K` has no more.
  for j in [0:K] do
    unless toFloat (legendrePair K μ[j]!).2.toRat.abs < 1e-45 do throw (.userError "a latitude is not a zero")
    unless j = 0 || μ[j]!.raw < μ[j - 1]!.raw do throw (.userError "the latitudes are not in order")
  let weight := tabulate K fun j => Id.run do
    let mut s : Fix := 0
    let mut a : Fix := 0
    let mut b : Fix := 1
    for n in [0:K] do
      s := s + (2 * n + 1 : Nat) * b * b
      (a, b) := (b, ((2 * n + 1 : Nat) * μ[j]! * b - (n : Fix) * a) / (n + 1 : Nat))
    return 1 / s
  let cosine := μ.map fun x => Fix.sqrt (1 - x * x)
  let (invCos, ε, P, wave) := (t.invCos, t.ε, t.P, t.wave)

  -- Estimates: errors of the latitudes, weights, Legendre functions and of `RACTHE`.
  let cosF := cosine.map Fix.float
  let weightF := weight.map Fix.float
  let weightError := weightF.map fun w => (10 + 2 * fix (K * K) * w.sqrt) * u
  let Pf := P.map fun p => p.map fun q => q.map fun x => x.float.abs
  let PError := tabulate K fun j => tabulate (N + 1) fun m => tabulate (N + 2) fun n =>
    if n < m then 0 else
      let slope := fix (n + 1) * (ε[m]!)[n]!.float * (if n = 0 then 0 else ((Pf[j]!)[m]!)[n - 1]!)
        + fix n * (ε[m]!)[n + 1]!.float * ((Pf[j]!)[m]!)[n + 1]!
      u * (2 * fix (n + 4) * (fix (2 * n + 1)).sqrt + 2 * slope / cosF[j]! ^ 2)
  let invCosError := cosF.map fun c => (4 + 4 / c ^ 2) * u
  let invCosF := invCos.map Fix.float

  let rat (a : Array Fix) : Array ℚ := a.map Fix.toRat
  check rows path "SUGAW" "`PL`" (← d.values path "mu" 0 0 K) (rat μ) fun _ => 4 * u
  check rows path "SUGAW" "`PW`" (← d.values path "gw" 0 0 K) (rat weight) fun j => weightF[j]! * weightError[j]!
  let orders := (Array.range (N + 1)).flatMap fun m => tabulate (N + 2 - m) fun k => (m, m + k)
  let index (i : Nat) := (i % (K / 2), orders[i / (K / 2)]!)
  let got ← orders.mapM fun (m, n) => d.values path "rpnm" (100 * m + n) 0 (K / 2)
  check rows path "SUPOL" "`PDDPOL`" got.flatten
    (tabulate (orders.size * (K / 2)) fun i => let (j, m, n) := index i; ((P[j]!)[m]!)[n]!.toRat)
    fun i => let (j, m, n) := index i; ((PError[j]!)[m]!)[n]!

  -- Reading fields.
  let spectral (name : String) : IO (Array (Array Cplx)) :=
    (Array.range (N + 1)).mapM fun m => do
      let re ← d.values path name (100 * m) m (N + 1 - m)
      let im ← d.values path name (100 * m + 1) m (N + 1 - m)
      return tabulate (N + 3) fun n => if m ≤ n ∧ n ≤ N then ⟨.ofRat re[n - m]!, .ofRat im[n - m]!⟩ else 0
  let gridValues (name : String) : IO (Array ℚ) := do
    let columns ← (Array.range L).mapM fun i => d.values path name i 0 K
    return tabulate (K * L) fun k => (columns[k % L]!)[k / L]!

  -- From spectral space to the grid. `bound` bounds the terms that make up a coefficient.
  let toGrid (quantity name : String) (x : Array (Array Cplx)) (bound : Array (Array Float))
      (scaled : Bool) (rotated : Bool := false) : IO Unit := do
    let want := (t.toGrid x scaled rotated).map Fix.toRat
    let estimate := tabulate K fun j => Id.run do
      let mut e : Float := 0
      for m in [0:N + 1] do
        let mut t : Float := 0
        for n in [m:N + 2] do
          t := t + (bound[m]!)[n]! * (((PError[j]!)[m]!)[n]! + ((Pf[j]!)[m]!)[n]! * ((fix N + 20) * u + if scaled then invCosError[j]! else 0))
        e := e + 2 * (if scaled then invCosF[j]! else 1) * (if rotated then fix m else 1) * t
      return e
    check rows path "INV_TRANS" quantity (← gridValues name) want (fun k => estimate[k / L]!) limit

  let ζ ← spectral "in_vor"
  let δ ← spectral "in_div"
  let x ← spectral "in_sca"
  let lap := tabulate (N + 4) inverseLaplacian
  let at' (f : Array (Array Cplx)) (m n : Nat) : Cplx := if m ≤ n ∧ n ≤ N then (f[m]!)[n]! else 0
  let windBound (ψ χ : Nat → Nat → Cplx) (m n : Nat) : Float :=
    fix m * (χ m n).size + (if n = 0 then 0 else fix (n - 1) * (ε[m]!)[n]!.float * (ψ m (n - 1)).size)
      + fix (n + 2) * (ε[m]!)[n + 1]!.float * (ψ m (n + 1)).size
  let ψ (m n : Nat) : Cplx := (at' ζ m n).scale lap[n]!
  let χ (m n : Nat) : Cplx := (at' δ m n).scale lap[n]!
  let minus (f : Nat → Nat → Cplx) (m n : Nat) : Cplx := 0 - f m n
  let once {α : Type} [Zero α] (f : Nat → Nat → α) := t.once f
  let wind := t.wind
  toGrid "scalar" "out_s" (once (at' x)) (once fun m n => (at' x m n).size) false
  toGrid "north-south derivative" "out_ns" (once (wind (minus (at' x)) fun _ _ => 0))
    (once (windBound (at' x) fun _ _ => 0)) true
  toGrid "east-west derivative" "out_ew" (once (at' x)) (once fun m n => (at' x m n).size) true true
  toGrid "`u`" "out_u" (once (wind ψ χ)) (once (windBound ψ χ)) true
  toGrid "`v`" "out_v" (once (wind (minus χ) ψ)) (once (windBound χ ψ)) true

  -- From the grid to spectral space: coefficients for `n ≤ N + 1`, and their estimates.
  let toSpectral (name : String) (scaled : Bool) : IO (Array (Array Cplx) × Array (Array Float)) := do
    let g := (← gridValues name).map Fix.ofRat
    let fourier := tabulate K fun j => tabulate (N + 1) fun m => Id.run do
      let mut re : Fix := 0
      let mut im : Fix := 0
      for i in [0:L] do
        let (c, t) := wave[m * i % L]!
        let v := g[j * L + i]!
        re := re + v * c
        im := im - v * t
      let f := (if scaled then invCos[j]! else 1) / (L : Fix)
      return (⟨f * re, f * im⟩ : Cplx)
    let size := tabulate K fun j => Id.run do
      let mut s : Float := 0
      for i in [0:L] do s := s + g[j * L + i]!.float.abs
      return s / fix L * if scaled then invCosF[j]! else 1
    let values := once fun m n => Id.run do
      let mut s : Cplx := 0
      for j in [0:K] do s := s + (fourier[j]!)[m]!.scale (weight[j]! * ((P[j]!)[m]!)[n]!)
      return s
    let errors := once fun m n => Id.run do
      let mut s : Float := 0
      for j in [0:K] do
        let relative := weightError[j]! + (fix K + 20) * u + if scaled then 2 * invCosError[j]! else 0
        s := s + weightF[j]! * size[j]! * (((PError[j]!)[m]!)[n]! + ((Pf[j]!)[m]!)[n]! * relative)
      return s
    return (values, errors)

  let compareSpectral (quantity name : String) (want : Array (Array Cplx)) (e : Array (Array Float)) : IO Unit := do
    let got ← spectral name
    let pairs := (Array.range (N + 1)).flatMap fun m => tabulate (N + 1 - m) fun k => (m, m + k)
    let parts (f : Array (Array Cplx)) :=
      (pairs.map fun p => ((f[p.1]!)[p.2]!).re.toRat) ++ pairs.map fun p => ((f[p.1]!)[p.2]!).im.toRat
    check rows path "DIR_TRANS" quantity (parts got) (parts want) (fun i =>
      let p := pairs[i % pairs.size]!
      (e[p.1]!)[p.2]!) limit

  let (s, es) ← toSpectral "in_s" false
  compareSpectral "scalar" "out_sca" s es
  let (U, eU) ← toSpectral "in_u" true
  let (V, eV) ← toSpectral "in_v" true
  /- `vorticity m U V n` for `n ≤ N` -/
  let curl (U V : Array (Array Cplx)) := once fun m n => if N < n then 0 else
    ((V[m]!)[n]!).rotate m - ((U[m]!)[n + 1]!).scale (n * (ε[m]!)[n + 1]!)
      + if n = 0 then 0 else ((U[m]!)[n - 1]!).scale ((n + 1 : Nat) * (ε[m]!)[n]!)
  let curlError (eU eV : Array (Array Float)) := once fun m n => if N < n then 0 else
    fix m * (eV[m]!)[n]! + fix n * (ε[m]!)[n + 1]!.float * (eU[m]!)[n + 1]!
      + if n = 0 then 0 else fix (n + 1) * (ε[m]!)[n]!.float * (eU[m]!)[n - 1]!
  compareSpectral "vorticity" "out_vor" (curl U V) (curlError eU eV)
  compareSpectral "divergence" "out_div" (curl (V.map fun v => v.map fun x => 0 - x) U) (curlError eV eU)

def main : List String → IO UInt32 := compareAll compareFile

import Bjerknes.Dynamics.Pentadiagonal
import Bjerknes.Numeric.Comparison
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Compare the semi-implicit solver of OpenIFS with its definition

Usage: `lake env lean --run solver/Solver.lean FILE.out...`, for files written by `driver.F90`.

The formulas `plusOf`, `minusOf`, `couple` and `solveChains` hold for any field. Here they are evaluated
with complex numbers whose parts are rational, on exactly the numbers that the Fortran routine read. So
there is no rounding, with one exception: `epsilon` contains a square root, which is taken to 60 decimal
places.

The estimate adds the largest possible rounding error of every operation to first order. It is not
proved.
-/

open Bjerknes.Dynamics Bjerknes.Numeric

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r => by nlinarith [sq_nonneg r]⟩

/-- Complex numbers with rational parts. -/
abbrev Complexℚ := QuadraticAlgebra ℚ (-1) 0

def real (x : ℚ) : Complexℚ := ⟨x, 0⟩

/-- The square root to 60 decimal places. -/
def sqrtQ (x : ℚ) : ℚ :=
  let s := 10 ^ 60
  (Nat.sqrt (x.num.toNat * s ^ 2 / x.den) : ℚ) / s

/-- `epsilon`. -/
def epsilonQ (m n : ℕ) : ℚ := sqrtQ (((n : ℚ) ^ 2 - m ^ 2) / (4 * n ^ 2 - 1))

def size (z : Complexℚ) : Float :=
  let (x, y) := (toFloat z.re, toFloat z.im)
  (x * x + y * y).sqrt

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let one (name : String) (row : ℕ := 0) : IO ℚ := return (← d.values path name 0 row 1)[0]!
  let N := (← one "truncation").num.toNat
  let h := (← one "tdt") * (← one "rbt") / 2
  let f := 2 * h * (← one "romega")
  let lap ← d.values path "rlapdi" 0 0 (N + 1)
  for m in [0:N + 1] do
    let a := max m 1
    let count := N + 1 - a
    -- The coefficients, indexed by the total wavenumber.
    let fromTable {β : Type} [Inhabited β] (g : ℕ → β) : ℕ → β :=
      let t := table (N + 3) g
      fun n => t[n]!
    let ε := fromTable (epsilonQ m)
    let α := fromTable (coriolisAlpha f m)
    let rot := fromTable fun n => (⟨1, -α n⟩ : Complexℚ)
    let plus := fromTable fun n => real (if n ≤ N then plusOf f ε n else 0)
    let minus := fromTable fun n => real (minusOf f ε n)
    for k in [1:4] do
      let column := 100 * m + 10 * k
      let read (name : String) : IO (Array Complexℚ) := do
        let re ← d.values path name column a count
        let im ← d.values path name (column + 1) a count
        return table count fun i => ⟨re[i]!, im[i]!⟩
      let field (x : Array Complexℚ) (n : ℕ) : Complexℚ := if a ≤ n then x[n - a]! else 0
      let parts (x : Array Complexℚ) : Array ℚ := x.map (·.re) ++ x.map (·.im)
      let compare (routine quantity : String) (got want : Array Complexℚ) (e : ℕ → Float) : IO Unit :=
        check rows path routine quantity (parts got) (parts want) fun i => e (a + i % count)
      let range (g : ℕ → Complexℚ) : Array Complexℚ := table count fun i => g (a + i)
      /- Sum of the two terms of `couple`, without cancellation. -/
      let terms (x : ℕ → Float) (n : ℕ) : Float :=
        (if a < n then size (minus n) * x (n - 1) else 0) + if n < N then size (plus n) * x (n + 1) else 0

      -- SPCIMPFINIT: `coriolisAlpha` has 4 roundings, `plusOf` and `minusOf` have 7.
      let y := field (← read "init_in")
      let z := range fun n => y n / rot n
      compare "SPCIMPFINIT" "`PSPVOR`" (← read "init_vor") z
        fun n => 20 * u * size (y n)
      compare "SPCIMPFINIT" "`PSPAUX`" (← read "init_aux") (range (couple a N minus plus (field z)))
        fun n => 30 * u * terms (size <| y ·) n

      -- SPCIMPFSOLVE and SIMPLICO
      let l ← one "sivp" k
      let cl := fromTable fun n => real (if n ≤ N then h ^ 2 * lap[n]! * l else 0)
      let y := field (← read "solve_in")
      let mut estimate := Array.replicate (N + 1) 0.0
      for b in [a, a + 1] do
        if b ≤ N then
          let L := (N - b) / 2
          let sub := (table (L + 1) fun j => chainSub rot minus (b + 2 * j))
          let sup := (table (L + 1) fun j => chainSup rot plus (b + 2 * j))
          let diag := (table (L + 1) fun j => chainDiag a N rot minus plus cl (b + 2 * j))
          let rhs (j : ℕ) := y (b + 2 * j)
          let p := table (L + 1) fun j => size (pivot (sub[·]!) (diag[·]!) (sup[·]!) j)
          let g := table (L + 1) fun j => size (forward (sub[·]!) (diag[·]!) (sup[·]!) rhs j)
          let lower := sub.map size
          let upper := sup.map size
          -- Errors of the pivots and of the forward sweep. A coefficient has an error of 50 `u`.
          let mut ep := #[]
          let mut eg := #[]
          for j in [0:L + 1] do
            let n := b + 2 * j
            let inner := (if a < n then size (minus n * plus (n - 1)) else 0)
              + if n < N then size (plus n * minus (n + 1)) else 0
            let mut e := 60 * u * (size (rot n) + inner + size (cl n))
            let mut s := size (rhs j)
            let mut c := 0.0
            if 0 < j then
              e := e + lower[j]! * upper[j - 1]! / p[j - 1]! * (130 * u + ep[j - 1]! / p[j - 1]!)
              s := s + lower[j]! * g[j - 1]!
              c := lower[j]! * (eg[j - 1]! + 60 * u * g[j - 1]!)
            e := e + 5 * u * p[j]!
            ep := ep.push e
            eg := eg.push ((c + 5 * u * s) / p[j]! + g[j]! * (e / p[j]! + 10 * u))
          -- Errors of the backward sweep.
          let mut x := g[L]!
          let mut ex := eg[L]!
          estimate := estimate.set! (b + 2 * L) ex
          for i in [0:L] do
            let j := L - 1 - i
            let w := upper[j]! / p[j]!
            ex := eg[j]! + w * (ex + x * (ep[j]! / p[j]! + 65 * u)) + 5 * u * (g[j]! + w * x)
            x := size (elimination (sub[·]!) (diag[·]!) (sup[·]!) rhs L j)
            estimate := estimate.set! (b + 2 * j) ex
      compare "SPCIMPFSOLVE" "`PSPDIVP`, with `SIMPLICO`" (← read "solve_div")
        (range (solveChains a N rot minus plus cl y)) (estimate[·]!)

      -- SPCIMPFPOST
      let v := field (← read "post_in")
      let x := field (← read "post_div")
      compare "SPCIMPFPOST" "`PSPVOR`" (← read "post_vor")
        (range fun n => v n - couple a N minus plus x n / rot n)
        fun n => u * (3 * size (v n) + 30 * terms (size <| x ·) n)

def main : List String → IO UInt32 := compareAll compareFile

import Bjerknes.Numeric.Comparison
import Bjerknes.Physics.CloudLimiter
import Bjerknes.Physics.CloudSolver

/-!
# Compare the limiter and the solver of the cloud scheme of OpenIFS with their definitions

Usage: `lake env lean --run cloudsc/Cloudsc.lean FILE.out...`, for files written by `driver.F90`.

The definitions in `CloudLimiter.lean` and `CloudSolver.lean` hold for any field. Here they are evaluated with
fractions, on exactly the numbers that the Fortran had at that point. Each of the three steps starts from the numbers
that the Fortran has before it: the limiter, the solution, and the removal of small amounts.

The estimates are multiples of the relative rounding error `u`, chosen to be safe. They are not proved.
-/

open Bjerknes.Physics Bjerknes.Numeric

/-! Evaluating the definitions as they are would compute the same numbers many times. Here arrays store them. -/

def store {n : ℕ} (f : Fin n → ℚ) : Array ℚ := Array.ofFn f
def load {n : ℕ} (a : Array ℚ) (i : Fin n) : ℚ := a.getD i 0
def store₂ {n : ℕ} (f : Fin n → Fin n → ℚ) : Array (Array ℚ) := Array.ofFn fun i => Array.ofFn (f i)
def load₂ {n : ℕ} (a : Array (Array ℚ)) (i j : Fin n) : ℚ := (a.getD i #[]).getD j 0

theorem load_store {n : ℕ} (f : Fin n → ℚ) : load (store f) = f := by funext i; simp [load, store]
theorem load₂_store₂ {n : ℕ} (f : Fin n → Fin n → ℚ) : load₂ (store₂ f) = f := by funext i j; simp [load₂, store₂]

/-- `limitInOrder`. -/
def limit (ε : ℚ) (q : Fin 5 → ℚ) (A : Fin 5 → Fin 5 → ℚ) (order : List (Fin 5)) : Array (Array ℚ) :=
  order.foldl (fun a j => store₂ (limitLosses ε q (load₂ a) j)) (store₂ A)

theorem limit_eq (ε : ℚ) (q : Fin 5 → ℚ) (A : Fin 5 → Fin 5 → ℚ) (order : List (Fin 5)) :
    load₂ (limit ε q A order) = limitInOrder ε q A order := by
  induction order generalizing A with
  | nil => exact load₂_store₂ A
  | cons j l ih =>
    have := ih (limitLosses ε q A j)
    simpa only [limit, limitInOrder, List.foldl_cons, load₂_store₂] using this

/-- `eliminate`. -/
def solve : (n : ℕ) → (Fin n → Fin n → ℚ) → (Fin n → ℚ) → Array ℚ
  | 0, _, _ => #[]
  | n + 1, M, y =>
    let m := store₂ (reduced M)
    let z := store fun j : Fin n => y j.succ - M j.succ 0 / M 0 0 * y 0
    let x := solve n (load₂ m) (load z)
    let first := (y 0 - ∑ k : Fin n, M 0 k.succ * load x k) / M 0 0
    store (Fin.cons first (load x) : Fin (n + 1) → ℚ)

theorem solve_eq : ∀ (n : ℕ) (M : Fin n → Fin n → ℚ) (y : Fin n → ℚ), load (solve n M y) = eliminate n M y
  | 0, _, _ => funext fun i => i.elim0
  | n + 1, M, y => by simp only [solve, eliminate, load_store, load₂_store₂, solve_eq n]

/-- The kinds of water in the order of the program. -/
def water : Fin 5 → Water := ![.liquid, .ice, .rain, .snow, .vapour]

/-- What `cloudLimiter_ge` and `resetSmall_budget` assume about the numbers that enter. `cloudLimiter_ge` also assumes
that the kinds are in order; see below. -/
def assumptions (q fall : Fin 5 → ℚ) (A B : Fin 5 → Fin 5 → ℚ) : Bool :=
  let all := List.finRange 5
  let allowed (paths : List (Water × Water)) :=
    all.all fun a => all.all fun b => a = b || A b a ≤ 0 || (water a, water b) ∈ paths
  all.all (fun a => 0 ≤ q a && 0 ≤ fall a && 0 ≤ A a a && all.all fun b => 0 ≤ B a b && (a = b || A a b = -A b a)) &&
    ∑ k, max (-A 4 k) 0 ≤ q 4 && fall 4 + B 4 4 = 0 && (allowed coldPaths || allowed warmPaths)

def levels : ℕ := 137
def columns : List ℕ := (List.range 20).map (5 * · + 1)
def kinds : List String := ["liquid", "ice", "rain", "snow", "vapour"]
def vapour : Fin 5 := 4
/-- `ZEPSEC`. -/
def ε : ℚ := parseHex "3D06849B86A12B9B" |>.getD 0

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let top := (← d.values path "const" 0 0 1)[0]!.floor.toNat
  let float (x : ℚ) := (toFloat x).abs
  IO.println "In states 1 and 2 `cloudLimiter_ge` and `resetSmall_budget` apply at all points.\n"
  for n in [1, 2, 3] do
    let mut limited := 0
    let mut changed := 0
    let mut ties := 0
    let mut reset := 0
    let mut lowest : ℚ := 0
    let mut gap : ℚ := 0
    -- All layers together, by quantity: results, exact values and estimates.
    let mut all : Array (Array ℚ × Array ℚ × Array Float) := Array.replicate 8 (#[], #[], #[])
    for c in columns do
      for k in [top - 1:levels] do
        let vector (name : String) := do
          let a ← d.values path s!"{name}{n}" c (5 * k) 5
          return fun (i : Fin 5) => a.getD i 0
        let matrix (name : String) := do
          let a ← d.values path s!"{name}{n}" c (25 * k) 25
          return fun (i j : Fin 5) => a.getD (i.val + 5 * j.val) 0
        let q ← vector "q"
        let A ← matrix "A"
        let L ← matrix "L"
        let B ← matrix "B"
        let fall ← vector "fall"
        let order := (← d.values path s!"order{n}" c (5 * k) 5).toList.map fun x => Fin.ofNat 5 (x.floor.toNat - 1)
        let fail (m : String) : IO Unit := throw (.userError s!"{path}: state {n}, column {c}, layer {k + 1}: {m}")
        if n ≤ 2 then unless assumptions q fall A B do fail "the assumptions of the theorems do not hold"
        -- The sum of the losses can be small although its terms are not. Then its relative error is large.
        let weight (A : Fin 5 → Fin 5 → ℚ) (j : Fin 5) : Float :=
          float (∑ b, |A j b|) / float (max (-∑ b, A j b) (max (q j) ε))
        -- The order is that of the parts that the kinds can afford.
        unless (List.finRange 5).all (order.contains ·) do fail "the order leaves out a kind"
        let parts := store (affordable ε q A)
        let part : Fin 5 → ℚ := load parts
        for (a, b) in order.zip order.tail do
          if part b < part a then
            ties := ties + 1
            unless float (part a - part b) ≤ 10 * u * (1 + weight A a + weight A b) do fail "wrong order"
        -- Rounding can change the order of two kinds. In states 1 and 2 the limiter gives the same in the exact
        -- order, so `cloudLimiter_ge` holds for its result.
        if n ≤ 2 then
          let sorted := order.mergeSort (part · ≤ part ·)
          unless limit ε q A sorted = limit ε q A order do fail "the order matters"
        if (List.finRange 5).any (part · < 1) then limited := limited + 1
        let exact := limit ε q A order
        let want : Fin 5 → Fin 5 → ℚ := load₂ exact
        if (List.finRange 5).any fun i => (List.finRange 5).any fun j => want i j ≠ A i j then changed := changed + 1
        -- A kind that can afford its losses adds no error, as the factor is exactly 1.
        let mut reach : Float := 0
        let mut done := []
        for j in order do
          let now := limit ε q A done
          if affordable ε q (load₂ now) j < 1 then reach := reach + 1 + weight (load₂ now) j
          done := done ++ [j]
        let errors := reach
        for i in List.finRange 5 do
          for j in List.finRange 5 do
            all := all.modify 0 fun (x, y, z) =>
              (x.push (L i j), y.push (want i j), z.push (20 * u * errors * float (want i j)))
        -- The solution. No entry of the inverse of the matrix is negative, so it turns a bound of the errors on the
        -- right into one of the errors of the solution.
        let m := store₂ (cloudMatrix fall B)
        let M : Fin 5 → Fin 5 → ℚ := load₂ m
        let right := store fun j : Fin 5 => q j + ∑ b, L j b
        let y : Fin 5 → ℚ := load right
        lowest := right.foldl min lowest
        let solution := solve 5 M y
        let x : Fin 5 → ℚ := load solution
        unless (List.finRange 5).all fun j => ∑ k, M j k * x k = y j do fail "not a solution"
        let sizes := store fun j : Fin 5 => |q j| + ∑ b, |L j b| + ∑ k, |M j k| * |x k|
        let bounds := solve 5 M (load sizes)
        let bound : Fin 5 → ℚ := load bounds
        let got ← vector "x"
        for j in List.finRange 5 do
          all := all.modify (1 + j) fun (a, b, z) => (a.push (got j), b.push (x j), z.push (20 * u * float (bound j)))
        -- The removal of small amounts.
        let final ← vector "end"
        let removed := store (resetSmall ε vapour got)
        let want : Fin 5 → ℚ := load removed
        if (List.finRange 5).any fun j => want j ≠ got j then reset := reset + 1
        -- What `resetSmall_budget` has on the right besides the total.
        gap := max gap |∑ j with j ≠ vapour ∧ got j < ε, (fall j + B j j) * got j|
        for j in List.finRange 5 do
          all := all.modify (if j = vapour then 6 else 7) fun (a, b, z) =>
            (a.push (final j), b.push (want j), z.push (if j = vapour then 5 * u * float (∑ i, |got i|) else 0))
    let compare (what : String) (i : ℕ) := do
      let (got, want, estimates) := all[i]!
      check rows path "CLOUDSC" what got want fun k => estimates[k]!
    compare "exchanges after the limiter" 0
    for (kind, j) in kinds.zipIdx do compare s!"solution: {kind}" (1 + j)
    compare "after removal of small amounts: vapour" 6
    compare "after removal of small amounts: others" 7
    IO.println s!"State {n}, {columns.length * (levels + 1 - top)} points: some kind cannot afford its losses at \
      {limited}, the limiter changes the exchanges at {changed}, small amounts are removed at {reset}. Rounding changes \
      the order of two kinds at {ties}. After the limiter no amount is further below zero than \
      {short (float lowest)} kg/kg. The removal of small amounts changes the water budget of a layer by at most \
      {short (float gap)} kg/kg.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

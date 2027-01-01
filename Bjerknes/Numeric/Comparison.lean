module

public import Bjerknes.Numeric.Binary64
public import Bjerknes.Numeric.Bounds
public import Std.Data.HashMap

/-!
# Comparing Fortran output with the definitions

Shared by the programs that evaluate definitions without rounding on the numbers that a Fortran routine
read, and compare the results with the numbers that it wrote. A comparison fails if an error exceeds the
rounding estimate, if an estimate is not small, or if a number is missing. The estimates are given by
the programs. They are not proved. No proof uses this file.
-/

@[expose] public section

namespace Bjerknes.Numeric

/-- Half the distance from 1 to the next binary64 number: the largest relative rounding error. -/
def u : Float := 1.1102230246251565e-16

/-- Estimates above this share of the largest value would let a wrong definition pass. -/
def estimateLimit : Float := 1e-11

structure Row where
  routine : String
  quantity : String
  count : Nat := 0
  /-- Largest error and largest estimate, relative to the largest value in the column. -/
  error : Float := 0
  estimate : Float := 0
  /-- Largest ratio of an error to its estimate. -/
  ratio : Float := 0

/-- The numbers of one file, by name, row and column. -/
abbrev Data := Std.HashMap (String × Nat × Nat) ℚ

/-- Read lines "name row column value", the value as 16 hexadecimal digits. -/
def readData (path : System.FilePath) : IO Data := do
  let mut out : Data := {}
  for line in ← IO.FS.lines path do
    let fail {β : Type} : IO β := throw (.userError s!"{path}: unexpected line: {line}")
    match (line.split ' ').toStringList with
    | [name, k, c, h] =>
      let some k := k.toNat? | fail
      let some c := c.toNat? | fail
      let some v := parseHex h | fail
      if out.contains (name, k, c) then fail
      out := out.insert (name, k, c) v
    | _ => fail
  return out

/-- `count` values of a quantity, from row `first` on. -/
def Data.values (d : Data) (path : System.FilePath) (name : String) (c first count : ℕ) :
    IO (Array ℚ) :=
  (Array.range count).mapM fun i => match d[(name, first + i, c)]? with
    | some v => pure v
    | none => throw (.userError s!"{path}: missing: {name} {first + i} {c}")

/-- Compare the numbers `got` of a routine with the exact values `want`. Estimates may be at most `limit` times the
largest value. -/
def check (rows : IO.Ref (Array Row)) (path : System.FilePath) (routine quantity : String)
    (got want : Array ℚ) (estimate : ℕ → Float) (limit : Float := estimateLimit) : IO Unit := do
  let fail {β : Type} (m : String) : IO β := throw (.userError s!"{path}: {m}")
  let abs (x : ℚ) : Float := (toFloat x).abs
  unless got.size == want.size do fail s!"{quantity}: wrong number of values"
  let size := (want.map abs).foldl max 0
  let mut w : Row := { routine, quantity }
  for i in [0:want.size] do
    let error := abs (got[i]! - want[i]!)
    let e := estimate i
    unless error ≤ e do
      fail s!"{routine}, {quantity} {i}: error {short error}, estimate {short e}"
    unless e ≤ limit * size do
      fail s!"{routine}, {quantity} {i}: estimate {short e} is too large to test {short size}"
    -- Where the estimate is zero, so is the error.
    let ratio := if e == 0 then 0 else error / e
    w := { w with
      count := w.count + 1, error := max w.error (if size == 0 then 0 else error / size)
      estimate := max w.estimate (if size == 0 then 0 else e / size), ratio := max w.ratio ratio }
  rows.modify fun a => match a.findIdx? fun v => v.routine == routine && v.quantity == quantity with
    | none => a.push w
    | some j => a.modify j fun v => { v with
        count := v.count + w.count, error := max v.error w.error
        estimate := max v.estimate w.estimate, ratio := max v.ratio w.ratio }

/-- Print the results. -/
def printTable (rows : Array Row) : IO Unit := do
  IO.println "| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |"
  IO.println "|---|---|---|---|---|---|"
  for w in rows do
    IO.println s!"| `{w.routine}` | {w.quantity} | {w.count} | {short w.error} | {short w.estimate} | \
      {short w.ratio} |"

/-- Compare every file and print one table. -/
def compareAll (compareFile : IO.Ref (Array Row) → System.FilePath → IO Unit) (args : List String) :
    IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "no files given"
    return 1
  let rows ← IO.mkRef #[]
  for a in args do compareFile rows a
  IO.println s!"{args.length} files, all errors within the rounding estimate.\n"
  printTable (← rows.get)
  return 0

end Bjerknes.Numeric

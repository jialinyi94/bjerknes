module

public import Bjerknes.Numeric.Binary64

/-!
# Evaluation with 200 binary digits after the point

The definitions in `Bjerknes/Spectral` contain square roots, cosines and zeros of polynomials, so they cannot be
evaluated without rounding. This file follows their formulas with numbers of a fixed precision. These are ordinary
programs: nothing proves that they evaluate the definitions. The comparisons with the Fortran in `transform/` and
`step/` use them.
-/

@[expose] public section

namespace Bjerknes.Numeric

/-- A number with 200 binary digits after the point. -/
structure Fix where
  /-- The number times `2 ^ 200`. -/
  raw : Int
deriving Inhabited

namespace Fix

def digits : Nat := 200
def unit : Int := 2 ^ digits
def ofInt (n : Int) : Fix := ⟨n * unit⟩
def ofRat (q : ℚ) : Fix := ⟨(q * unit).floor⟩
def toRat (x : Fix) : ℚ := x.raw / unit
def float (x : Fix) : Float := toFloat x.toRat
instance : Add Fix := ⟨fun x y => ⟨x.raw + y.raw⟩⟩
instance : Sub Fix := ⟨fun x y => ⟨x.raw - y.raw⟩⟩
instance : Neg Fix := ⟨fun x => ⟨-x.raw⟩⟩
instance : Mul Fix := ⟨fun x y => ⟨(x.raw * y.raw) >>> digits⟩⟩
instance : Div Fix := ⟨fun x y => ⟨x.raw * unit / y.raw⟩⟩
instance (n : Nat) : OfNat Fix n := ⟨ofInt n⟩
instance : NatCast Fix := ⟨fun n => ofInt n⟩
def sqrt (x : Fix) : Fix := ⟨Nat.sqrt (x.raw * unit).toNat⟩

/-- `arctan (1 / k)` from its series. -/
def arctanInv (k : Nat) : Fix := Id.run do
  let mut power := ofInt 1 / ofInt k
  let mut sum := power
  for i in [1:100] do
    power := -(power / ofInt (k * k))
    sum := sum + power / ofInt (2 * i + 1)
  return sum

/-- Machin's formula. -/
def pi : Fix := 16 * arctanInv 5 - 4 * arctanInv 239

/-- Cosine and sine from their series, for arguments up to `2 π`. -/
def cosSin (x : Fix) : Fix × Fix := Id.run do
  let mut term : Fix := 1
  let mut c : Fix := 1
  let mut s : Fix := 0
  for i in [1:90] do
    term := term * x / ofInt i
    match i % 4 with
    | 0 => c := c + term
    | 1 => s := s + term
    | 2 => c := c - term
    | _ => s := s - term
  return (c, s)

end Fix

namespace Fix

/-- The exponential function from its series, after halving the argument 8 times. -/
def exp (x : Fix) : Fix := Id.run do
  let y : Fix := ⟨x.raw >>> 8⟩
  let mut term : Fix := 1
  let mut s : Fix := 1
  for i in [1:60] do
    term := term * y / ofInt i
    s := s + term
  for _ in [0:8] do s := s * s
  return s

/-- The logarithm of a number between 0 and `e`, by Newton's method. -/
def log (x : Fix) : Fix := Id.run do
  let mut y : Fix := 0
  for _ in [0:60] do y := y + x / exp y - 1
  return y

/-- The hyperbolic tangent. Beyond 60 it is 1 up to the precision of `Float`. -/
def tanh (x : Fix) : Fix :=
  if x.float > 60 then 1 else if x.float < -60 then -1 else
    let e := exp x
    let f := exp (-x)
    (e - f) / (e + f)

/-- The angle of the point `(x, y)`, from `-π` to `π`, by Newton's method from a value in double precision. -/
def angle (y x : Fix) : Fix := Id.run do
  let r := sqrt (x * x + y * y)
  let mut t : Fix := ofRat ((ofBits (Float.atan2 y.float x.float).toBits).getD 0)
  for _ in [0:3] do
    let (c, s) := cosSin t
    t := t + (y * c - x * s) / r
  return t

end Fix

/-- Complex numbers. -/
structure Cplx where
  re : Fix
  im : Fix
deriving Inhabited

namespace Cplx

instance : Add Cplx := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub Cplx := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Cplx := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Zero Cplx := ⟨⟨0, 0⟩⟩
def scale (c : Fix) (x : Cplx) : Cplx := ⟨c * x.re, c * x.im⟩
/-- Multiplication by `i m`. -/
def rotate (m : Nat) (x : Cplx) : Cplx := ⟨-((m : Fix) * x.im), (m : Fix) * x.re⟩
def inv (x : Cplx) : Cplx :=
  let d := x.re * x.re + x.im * x.im
  ⟨x.re / d, -(x.im / d)⟩
def size (x : Cplx) : Float := x.re.float.abs + x.im.float.abs

end Cplx

/-! ### The definitions -/

def tabulate {α : Type} (n : Nat) (f : Nat → α) : Array α := (Array.range n).map f

/-- `epsilon`. -/
def epsilon (m n : Nat) : Fix := Fix.sqrt (Fix.ofInt ((n : Int) ^ 2 - m ^ 2) / Fix.ofInt (4 * n ^ 2 - 1))

/-- The Legendre polynomials of degree `n - 1` and `n`, not normalised. -/
def legendrePair (n : Nat) (x : Fix) : Fix × Fix := Id.run do
  let mut a : Fix := 0
  let mut b : Fix := 1
  for k in [0:n] do
    (a, b) := (b, ((2 * k + 1 : Nat) * x * b - (k : Fix) * a) / (k + 1 : Nat))
  return (a, b)

/-- `latitude`: the zeros, by Newton's method. -/
def latitudes (rows : Nat) : Array Fix := tabulate rows fun j => Id.run do
  let mut x := (Fix.cosSin (Fix.pi * (4 * j + 3 : Nat) / (4 * rows + 2 : Nat))).1
  for _ in [0:12] do
    let (a, b) := legendrePair rows x
    x := x - b * (1 - x * x) / ((rows : Fix) * (a - x * b))
  return x

/-- `legendre m n μ` for `n ≤ top`, from `recPoly`. `ε` are the values of `epsilon m`. -/
def legendreColumn (ε : Array Fix) (top m : Nat) (x : Fix) : Array Fix := Id.run do
  let s := Fix.sqrt (1 - x * x)
  let mut start : Fix := 1
  for k in [0:m] do
    start := start * s * Fix.sqrt ((2 * k + 3 : Nat) / (2 * k + 2 : Nat))
  let mut out := Array.replicate (top + 1) (0 : Fix)
  let mut a : Fix := 0
  let mut b := start
  for n in [m:top + 1] do
    out := out.set! n b
    (a, b) := (b, (x * b - ε[n]! * a) / ε[n + 1]!)
  return out

/-- The radius of the earth in the program, in metres. -/
def radius : Nat := 6371229

/-- `inverseLaplacian`. -/
def inverseLaplacian (n : Nat) : Fix :=
  if n = 0 then 0 else -(Fix.ofInt (radius ^ 2) / Fix.ofInt (n * (n + 1)))

/-! ### Between spectral coefficients and grid-point values -/

/-- What the transform needs for truncation `N` on `rows` latitudes, from north to south, and `2 * rows` longitudes. -/
structure Transform where
  N : Nat
  rows : Nat
  μ : Array Fix
  /-- The Gaussian weights; their sum is 1. -/
  weight : Array Fix
  /-- One over the radius of the earth times the cosine of latitude. -/
  invCos : Array Fix
  /-- `epsilon m n`, and 0 for `n ≤ m`. -/
  ε : Array (Array Fix)
  /-- `legendre m n` at latitude `j`. -/
  P : Array (Array (Array Fix))
  /-- Cosine and sine of the longitudes. -/
  wave : Array (Fix × Fix)
deriving Inhabited

namespace Transform

def make (N rows : Nat) : Transform :=
  let μ := latitudes rows
  let ε := tabulate (N + 1) fun m => tabulate (N + 4) fun n => if n ≤ m then 0 else epsilon m n
  let weight := μ.map fun x => Id.run do
    let mut s : Fix := 0
    let mut a : Fix := 0
    let mut b : Fix := 1
    for n in [0:rows] do
      s := s + (2 * n + 1 : Nat) * b * b
      (a, b) := (b, ((2 * n + 1 : Nat) * x * b - (n : Fix) * a) / (n + 1 : Nat))
    return 1 / s
  { N, rows, μ, weight, ε
    invCos := μ.map fun x => 1 / Fix.sqrt (1 - x * x) / (radius : Fix)
    P := tabulate rows fun j => tabulate (N + 1) fun m => legendreColumn ε[m]! (N + 2) m μ[j]!
    wave := tabulate (2 * rows) fun i => Fix.cosSin (2 * Fix.pi * (i : Fix) / ((2 * rows : Nat) : Fix)) }

variable (t : Transform)

/-- Each coefficient once, for `n ≤ N + 1`. -/
def once {α : Type} [Zero α] (f : Nat → Nat → α) : Array (Array α) :=
  tabulate (t.N + 1) fun m => tabulate (t.N + 2) fun n => if n < m then 0 else f m n

/-- The field with coefficients `x`, row by row. If `scaled`, it is divided by the radius and the cosine of latitude. If
`rotated`, its derivative with respect to longitude is taken. -/
def toGrid (x : Array (Array Cplx)) (scaled : Bool) (rotated : Bool := false) : Array Fix :=
  let L := 2 * t.rows
  let fourier := tabulate t.rows fun j => tabulate (t.N + 1) fun m => Id.run do
    let mut s : Cplx := 0
    for n in [m:t.N + 2] do s := s + ((x[m]!)[n]!).scale ((t.P[j]!)[m]!)[n]!
    if rotated then s := s.rotate m
    return if scaled then s.scale t.invCos[j]! else s
  tabulate (t.rows * L) fun k => Id.run do
    let F := fourier[k / L]!
    let mut s := F[0]!.re
    for m in [1:t.N + 1] do
      let (c, d) := t.wave[m * (k % L) % L]!
      s := s + 2 * (F[m]!.re * c - F[m]!.im * d)
    return s

/-- `m i χ + (n - 1) ε ψ - (n + 2) ε ψ` of `zonalWind` -/
def wind (ψ χ : Nat → Nat → Cplx) (m n : Nat) : Cplx :=
  (χ m n).rotate m + (if n = 0 then 0 else (ψ m (n - 1)).scale ((n - 1 : Nat) * (t.ε[m]!)[n]!))
    - (ψ m (n + 1)).scale ((n + 2 : Nat) * (t.ε[m]!)[n + 1]!)

/-- The coefficients of a field, for `n ≤ N + 1`. If `scaled`, the field is first divided by the radius and the cosine
of latitude. -/
def toSpectral (g : Array Fix) (scaled : Bool) : Array (Array Cplx) :=
  let L := 2 * t.rows
  let fourier := tabulate t.rows fun j => tabulate (t.N + 1) fun m => Id.run do
    let mut re : Fix := 0
    let mut im : Fix := 0
    for i in [0:L] do
      let (c, s) := t.wave[m * i % L]!
      let v := g[j * L + i]!
      re := re + v * c
      im := im - v * s
    let f := (if scaled then t.invCos[j]! else 1) / (L : Fix)
    return (⟨f * re, f * im⟩ : Cplx)
  t.once fun m n => Id.run do
    let mut s : Cplx := 0
    for j in [0:t.rows] do s := s + (fourier[j]!)[m]!.scale (t.weight[j]! * ((t.P[j]!)[m]!)[n]!)
    return s

/-- `vorticity m U V n` for `n ≤ N`, from the coefficients of the scaled wind. The divergence is `curl (-V) U`. -/
def curl (U V : Array (Array Cplx)) : Array (Array Cplx) :=
  t.once fun m n => if t.N < n then 0 else
    ((V[m]!)[n]!).rotate m - ((U[m]!)[n + 1]!).scale (n * (t.ε[m]!)[n + 1]!)
      + if n = 0 then 0 else ((U[m]!)[n - 1]!).scale ((n + 1 : Nat) * (t.ε[m]!)[n]!)

end Transform

end Bjerknes.Numeric

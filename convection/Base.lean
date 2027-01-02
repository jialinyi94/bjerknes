import Bjerknes.Numeric.Comparison
import Bjerknes.Numeric.RunningError

/-!
# Compare the search for the cloud base in OpenIFS with its definition

Usage: `lake env lean --run convection/Base.lean FILE.out...`, for files written by `base.F90`.

The formulas of `TestParcel.lean` and `ConvectiveAdjustment.lean` are repeated with 200 binary digits after the point.
Nothing proves that this is correct. The estimates of the rounding errors are those of `RunningError.lean`. They are
not proved.

Each parcel is followed from its start to its end with the numbers of this program alone, so its errors grow on the way.
-/

open Bjerknes.Numeric Approx

def layers : ℕ := 60

/-- The constants of the driver. -/
structure Constants where
  (e₀ r Lv Ls cp Rd g Lf : Approx)
  /-- The highest level of an ascent, and the highest departure level. -/
  (top highest : ℕ)

/-- The air of a column. Level `k` is at index `k`, and index 0 is not used. -/
structure Air where
  (t q qs geo th qh ph gh : Array Approx)
  (heat moisture stress : Approx)

/-- What the program knows while parcels rise. Numbers of an earlier parcel stay until another one replaces them. -/
structure State where
  (T Q L : Array Approx)
  (lab : Array ℕ)
  deriving Inhabited

/-- The end of an ascent. -/
structure Ascent where
  (base cloudTop : ℕ)
  (found stratiform : Bool)
  (speed : Array Approx)
  (cape : Approx)
  deriving Inhabited

structure Counts where
  (parcels clouds lower upper condense frozen half thick ends : ℕ := 0)

def sum (c : Counts) (d : Counts) : Counts :=
  ⟨c.parcels + d.parcels, c.clouds + d.clouds, c.lower + d.lower, c.upper + d.upper, c.condense + d.condense,
    c.frozen + d.frozen, c.half + d.half, c.thick + d.thick, c.ends + d.ends⟩

section

variable (c : Constants) (a : Air)

/-- The cloud base, for the mix of liquid and ice of the cloud scheme. -/
def cloudBase (p T q : Approx) : Approx :=
  let w := liquid T 23
  let (v, i) := (T - lit 32.19, T - lit (-0.7))
  let x := c.e₀ * (w * exp (lit 17.502 * (T - lit 273.16) / v) + (1 - w) * exp (lit 22.587 * (T - lit 273.16) / i)) / p
  let y := min (exact (1 / 2)) x
  let s := y * (1 / (1 - c.r * y))
  let growth := w * (lit (17.502 * (273.16 - 32.19)) / (v * v)) + (1 - w) * (lit (22.587 * (273.16 + 0.7)) / (i * i))
  p + min 0 (q - s) / (growth * (1 / (1 - c.r * x)) * s * (c.Rd * T / (c.cp * p)))

/-- The excess at the ground, with the square of the vertical speed, if the parcel from the ground rises. -/
def groundStart : Option (Approx × Approx × Approx) :=
  let n := layers
  let ρ := a.ph[n + 1]! / (c.Rd * (a.t[n]! * (1 + c.r * a.q[n]!)))
  let F := (a.heat * (1 / c.cp) + c.r * a.t[n]! * a.moisture) / ρ
  if F < 0 then
    let u := max (sqrt a.stress) (lit 0.1)
    let w := lit 1.2 * power (u * u * u - lit 1.5 * lit 0.4 * F * (a.gh[n]! - a.gh[n + 1]!) / a.t[n]!) 0.3333
    let excess (x : Approx) (least : ℚ) := max (-(lit 1.5) * x / (ρ * w)) (lit least)
    some (excess (a.heat * (1 / c.cp)) 0.2, excess a.moisture 1e-4, w * w + lit 0.1)
  else none

/-- Follow the parcel from level `k₀`. `t` and `q` are its excess, `k` the square of its speed, and `h` its dry static
energy. In the boundary layer scheme `inCloud` is 3. -/
def ascend (start : State) (k₀ : ℕ) (T₀ q₀ h₀ k : Approx) (inCloud : Approx) : State × Ascent × Counts := Id.run do
  let n := layers
  let dry (k : ℕ) := c.cp * a.th[k]! + a.gh[k]!
  let virtual (k : ℕ) := (1 + c.r * a.qh[k]!) * (dry k - a.gh[k]!) * (1 / c.cp)
  let mut s : State :=
    ⟨start.T.set! k₀ T₀, start.Q.set! k₀ q₀, start.L.set! k₀ 0, start.lab.set! k₀ 1⟩
  let mut r : Ascent := ⟨k₀, n - 1, false, false, (Array.replicate (n + 1) 0).set! k₀ k, 0⟩
  let mut count : Counts := { parcels := 1 }
  let mut h := h₀
  let mut b := ((1 + c.r * q₀) * T₀ - virtual k₀) * c.g / virtual k₀
  for j in [1:k₀ - c.top + 1] do
    let k := k₀ - j
    let dz := (a.gh[k]! - a.gh[k + 1]!) * (1 / c.g)
    let (qe, he) := ((a.qh[k + 1]! + a.qh[k]!) * exact (1 / 2), (dry (k + 1) + dry k) * exact (1 / 2))
    let (q, l) := (s.Q[k + 1]!, s.L[k + 1]!)
    let mut m : Approx := 0
    let mut q' : Approx := 0
    if k₀ == n then
      let ent := lit 0.8 / ((a.geo[k]! - a.gh[n + 1]!) * (1 / c.g)) + lit 2e-4
      m := min 1 (exact (1 / 2) * dz * (if 0 < l then ent * inCloud else ent))
      q' := (q * (1 - m) + 2 * m * qe) * (1 / (1 + m))
      h := (h * (1 - m) + 2 * m * he) * (1 / (1 + m))
    else
      let x := a.qs[k]! / a.qs[n]!
      m := min 1 (lit 0.4 * lit 1.75e-3 * dz * min 1 (x * x * x))
      q' := q * (1 - m) + qe * m
      h := h * (1 - m) + he * m
    if exact (1 / 2) < m then count := { count with half := count.half + 1 }
    let mut T := (h - a.gh[k]!) * (1 / c.cp)
    let before := q'
    let ((T', q''), condenses) := condense c.e₀ c.r c.Lv c.Ls a.ph[k]! (T, q')
    (T, q') := (T', q'')
    if condenses then count := { count with condense := count.condense + 1 }
    let d := if condenses then max (before - q') 0 else 0
    let ice := d * (liquid s.T[k + 1]! - liquid T)
    if 0 < ice then count := { count with frozen := count.frozen + 1 }
    let l' := exact (1 / 2) * (l + d)
    T := T + c.Lf * ice
    h := c.cp * T + a.gh[k]!
    s := { s with T := s.T.set! k T, Q := s.Q.set! k q', L := s.L.set! k l' }
    let b' := ((1 + c.r * q' - l') * T + c.Lf * ice - virtual k) * c.g / virtual k
    let work := (b' + b) * exact (1 / 2) * dz
    b := b'
    let old := r.speed[k + 1]!
    let new := (old * (1 - 2 * m) + 2 * work) * (1 / (1 + 2 * m))
    r := { r with speed := r.speed.set! k new, cape := r.cape + max 0 work }
    if 0 < l' && s.lab[k + 1]! == 1 then
      let pb := cloudBase c a.ph[k + 1]! s.T[k + 1]! q
      let lower := a.ph[k + 1]! - pb < pb - a.ph[k]!
      if lower && 0 < old then
        let j := Min.min (n - 1) (k + 1)
        s := { s with lab := (s.lab.set! j 2).set! k 2, L := s.L.set! (k + 1) (lit 1e-8) }
        r := { r with base := j, stratiform := true }
        count := { count with lower := count.lower + 1 }
      else if !lower && 0 < new then
        s := { s with lab := s.lab.set! k 2 }
        r := { r with base := k, stratiform := true }
        count := { count with upper := count.upper + 1 }
    if new < 0 then
      count := { count with ends := count.ends + 1 }
      if 0 < s.L[k + 1]! then
        r := { r with cloudTop := k, found := true }
        count := { count with clouds := count.clouds + 1 }
      return (s, r, count)
    s := { s with lab := s.lab.set! k (if 0 < l' then 2 else 1) }
  return (s, r, count)

/-- The start of the parcel from level `k` above the ground: temperature, humidity and dry static energy. `t` and `q`
are the excess. -/
def higherStart (k : ℕ) (t q : Approx) : Approx × Approx × Approx := Id.run do
  let dry (k : ℕ) := c.cp * a.th[k]! + a.gh[k]!
  if a.ph[layers + 1]! - a.ph[k - 1]! < 6000 then
    let mut (w, x, h) := ((0 : Approx), (0 : Approx), (0 : Approx))
    for i in [k + 1, k, k - 1] do
      if w < 5000 then
        let d := a.ph[i]! - a.ph[i - 1]!
        w := w + d
        x := x + a.qh[i]! * d
        h := h + dry i * d
    let mean := h / w + c.cp * t
    return ((mean - a.gh[k]!) * (1 / c.cp) + t, x / w + q, mean)
  return ((dry k - a.gh[k]!) * (1 / c.cp) + t, a.qh[k]! + q, dry k + c.cp * t)

end

/-- What the routine returns for one column. -/
structure Result where
  (s : State)
  (found stratiform : Bool)
  (base low cloudTop departure : Int)
  (speed : Array Approx)
  (cape wbase : Approx)

def search (c : Constants) (a : Air) (boundaryLayer : Bool) : Result × Counts := Id.run do
  let n := layers
  let blank : State := ⟨a.th, a.qh, Array.replicate (n + 1) 0, Array.replicate (n + 1) 0⟩
  let thickness (r : Ascent) := a.ph[r.base]! - a.ph[r.cloudTop]!
  let deep : Approx := 20000
  let root (x : Approx) := sqrt (max x 0)
  let mut s := blank
  let mut count : Counts := {}
  let mut excess : Approx × Approx := (0, 0)
  let mut r : Ascent := ⟨n, n - 1, false, false, Array.replicate (n + 1) 0, 0⟩
  if let some (t, q, k) := groundStart c a then
    excess := (t, q)
    let (T₀, q₀) := (((c.cp * a.th[n]! + a.gh[n]!) - a.gh[n]!) * (1 / c.cp) + t, a.qh[n]! + q)
    let (s', r', d) := ascend c a s n T₀ q₀ (c.cp * a.th[n]! + a.gh[n]! + c.cp * t) k (if boundaryLayer then 3 else 1)
    (s, r, count) := (s', r', sum count d)
  let mut cape := r.cape
  let tooThick := !boundaryLayer && deep < thickness r
  if tooThick then count := { count with thick := count.thick + 1 }
  let found := r.found && !tooThick
  let keep (k : ℕ) := boundaryLayer || r.cloudTop ≤ k
  let pick {α : Type} [Inhabited α] (x y : Array α) :=
    (Array.range (n + 1)).map fun k => if keep k then x[k]! else y[k]!
  let mut out : Result :=
    { s := ⟨pick s.T blank.T, pick s.Q blank.Q, pick s.L blank.L, pick s.lab blank.lab⟩
      found, stratiform := r.stratiform, low := if r.stratiform then r.base else -1
      base := if found then r.base else -1, cloudTop := if found then r.cloudTop else -1
      departure := if found then n else n - 1, speed := r.speed, cape
      wbase := if found then root r.speed[r.base]! else 0 }
  if boundaryLayer then return (out, count)
  for j in [1:n - c.highest + 1] do
    let k := n - j
    let limited (x : Approx) (least most : ℚ) := min (max (lit least) x) (lit most)
    let (t, q) := if k + 1 == n then (limited excess.1 0.2 1, limited excess.2 1e-4 5e-4) else (lit 0.2, lit 1e-4)
    let (T₀, q₀, h₀) := higherStart c a k t q
    let (s', r', d) := ascend c a s k T₀ q₀ h₀ 1 1
    r := r'
    s := s'
    count := sum count d
    cape := max cape r.cape
    if deep ≤ thickness r then
      let inside (i : ℕ) := r.cloudTop ≤ i && i ≤ k
      let pick {α : Type} [Inhabited α] (x y : Array α) :=
        (Array.range (n + 1)).map fun i => if inside i then x[i]! else y[i]!
      let labels := (Array.range (n + 1)).map fun i => if inside i then s.lab[i]! else if i < r.cloudTop then 0 else 1
      out := { out with
        s := ⟨pick s.T blank.T, pick s.Q blank.Q, pick s.L blank.L, labels⟩
        found := r.found, stratiform := false, base := r.base, low := -1, cloudTop := r.cloudTop, departure := k
        wbase := root r.speed[r.base]! }
      break
  return ({ out with cape }, count)

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 10
  let x := const.map exact
  let c : Constants := ⟨x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, x[6]!, x[7]!,
    const[8]!.num.toNat, const[9]!.num.toNat⟩
  let mut count : Counts := {}
  let mut (deep, shallow, high) := (0, 0, 0)
  for use in [0, 1] do
    for col in (List.range 40).map (· + 1) do
      let get (name : String) (size : ℕ := layers) := return #[0] ++ (← d.values path name col 0 size).map exact
      let one (name : String) := return (← get name 1)[1]!
      let a : Air := ⟨← get "ten", ← get "qen", ← get "qs", ← get "geo", ← get "th", ← get "qh",
        ← get "ph" (layers + 1), ← get "geoh" (layers + 1), ← one "heat", ← one "moisture", ← one "stress"⟩
      let (r, n) := search c a (use == 1)
      count := sum count n
      let col := col + 40 * use
      let number (b : Bool) : Int := if b then 1 else 0
      let want : Array Int := #[number r.found, number r.stratiform, r.base, r.low, r.cloudTop, r.departure]
      let got ← d.values path "int" col 0 6
      unless got == want.map fun x : Int => (x : Rat) do
        throw (.userError s!"{path}: column {col}: flags and levels {got} instead of {want}")
      let lab ← d.values path "lab" col 0 layers
      unless lab == (r.s.lab.extract 1 (layers + 1)).map fun x : ℕ => (x : Rat) do
        throw (.userError s!"{path}: column {col}: labels {lab} instead of {r.s.lab.extract 1 (layers + 1)}")
      if use == 0 && r.found then
        if r.departure == layers then shallow := shallow + 1 else deep := deep + 1
        if r.departure < layers - 1 then high := high + 1
      for (name, text, w) in [("tu", "temperature of the parcel", r.s.T), ("qu", "humidity of the parcel", r.s.Q),
          ("lu", "cloud water of the parcel", r.s.L), ("speed", "square of the speed", r.speed)] do
        let w := w.extract 1 (layers + 1)
        check rows path "CUBASEN" text (← d.values path name col 0 layers) (w.map (·.val.toRat))
          (fun i => 2 * w[i]!.err) 1e-6
      for (name, text, w) in [("cape", "CAPE", r.cape), ("wbase", "speed at the cloud base", r.wbase)] do
        check rows path "CUBASEN" text (← d.values path name col 0 1) #[w.val.toRat]
          (fun _ => 2 * w.err) 1e-6
  IO.println s!"{count.parcels} parcels rise, and {count.clouds} of them make a cloud that ends below the highest \
    level. The cloud base is the lower level {count.lower} times and the upper one {count.upper} \
    times. Vapour condenses in {count.condense} layers, and a part of it freezes in {count.frozen}. In \
    {count.half} layers the number of the mixing is above one half. \
    {count.parcels - count.ends} parcels reach the highest level. In the convection scheme {shallow} columns have \
    shallow convection and {deep} deep convection, {high} of them from a level above the lowest two. The cloud of the \
    parcel from the ground is too thick in {count.thick}.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

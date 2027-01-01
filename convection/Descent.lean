import Bjerknes.Numeric.CloudFormulas
import Bjerknes.Numeric.Comparison

/-!
# Compare the downdraught of OpenIFS with its definition

Usage: `lake env lean --run convection/Descent.lean FILE.out...`, for files written by `descent.F90`.

The formulas of `Downdraught.lean` and, for the evaporation, of `ConvectiveAdjustment.lean` are repeated with 200 binary
digits after the point. Nothing proves that this is correct. What these files leave open is written here: the
buoyancy, the air that it makes the downdraught take up, and the kinetic energy.

The estimates follow the rounding errors from level to level, as multiples of the relative rounding error `u`. They are
chosen to be safe, and are not proved.
-/

open Bjerknes.Numeric

instance : BEq Fix := ⟨fun x y => x.raw == y.raw⟩

def layers : ℕ := 60
def columns : List ℕ := (List.range 40).map (· + 1)

/-- One step of `ConvectiveAdjustment.lean` for a mix down to -38 °C: the surplus, the humidity of saturated air, and
what the program divides by. -/
def surplus (r e₀ p Lv Ls T q : Fix) : Fix × Float × Float :=
  let l := liquidPart 38 T
  let x := least (dec (1 / 2)) (e₀ * overMixed 38 T / p)
  let s := humidity r x
  let (v, w) := (T - dec 32.19, T - dec (-0.7))
  let slope := l * (dec 17.502 * (zero - dec 32.19) * Lv / (v * v))
    + (1 - l) * (dec 22.587 * (zero - dec (-0.7)) * Ls / (w * w))
  let divisor := 1 + s * (1 / (1 - r * x)) * slope
  ((q - s) / divisor, s.float, divisor.float)

def latent (Lv Ls T : Fix) : Fix := liquidPart 38 T * Lv + (1 - liquidPart 38 T) * Ls

def compareFile (rows : IO.Ref (Array Row)) (path : System.FilePath) : IO Unit := do
  let d ← readData path
  let const ← d.values path "const" 0 0 8
  let (e₀, r, Lv, Ls) := (dec const[0]!, dec const[1]!, dec const[2]!, dec const[3]!)
  let (cp, g, low, rate) := (dec const[4]!, dec const[5]!, const[6]!.num.toNat, dec const[7]!)
  let mut (ground, light, dry, most30, updraught, levels, late) := (0, 0, 0, 0, 0, 0, 0)
  for c in columns do
    let get (name : String) := return (← d.values path name c 0 layers).map dec
    let half (name : String) := return (← d.values path name c 0 (layers + 1)).map dec
    let (ph, gh) := (← half "ph", ← half "geoh")
    let (th, qh, geo, up) := (← get "th", ← get "qh", ← get "geo", ← get "mfu")
    let start := (← d.values path "start" c 0 1)[0]!.num.toNat
    -- Mass flux, temperature, humidity, and the fluxes, all positive downward, as the program read them.
    let mut (T, q, m, S, Q) := (← get "td0", ← get "qd0", (← get "mfd0").map (-·), (← get "mfds0").map (-·),
      (← get "mfdq0").map (-·))
    let none : Array Fix := .replicate layers 0
    let zeros : Array Float := .replicate layers 0
    let mut (taken, left, kin) := (none, none, none)
    let mut (eT, eq, em, eS, eQ) := (zeros, zeros, zeros, zeros, zeros)
    let mut (eTaken, eLeft, eKin) := (zeros, zeros, zeros)
    let mut rain := dec (← d.values path "rain0" c 0 1)[0]!
    let mut (eRain, o, eo, sum, eSum) := ((0 : Float), (0 : Fix), (0 : Float), (0 : Fix), (0 : Float))
    if start != 0 then
      for k in [start:layers] do
        if m[k - 1]! ≤ 0 then break
        levels := levels + 1
        let (m₀, e₁) := (m[k - 1]!, em[k - 1]!)
        let dz := (gh[k - 1]! - gh[k]!) / g
        -- `entrained`, or `nearGround_eq` for the lowest layers. Index `low - 1` is level `NJKT3`.
        let mut (enter, eEnter, leave, eLeave) := ((0 : Fix), (0 : Float), rate * m₀ * dz, (0 : Float))
        -- The differences of the geopotential lose some digits.
        let uz := u * (10 + 3 * (gh[k - 1]!.float / (gh[k - 1]! - gh[k]!).float))
        eLeave := leave.float * (uz + e₁ / m₀.float)
        if k + 1 > low then
          let share := (ph[k]! - ph[k - 1]!) / (ph[layers]! - ph[low - 1]!)
          leave := m[low - 1]! * share
          -- If the downdraught starts below, this is zero.
          eLeave := if leave == 0 then 0 else leave.float * (em[low - 1]! / m[low - 1]!.float + 60 * u)
          if leave == 0 && k == start then late := late + 1
        else
          let wanted := leave + o * dz * m₀
          let most₁ := dec 0.3 * m₀
          let most₂ := dec 0.75 * up[k]! - (m₀ - leave)
          enter := most (least (least wanted most₁) most₂) 0
          -- Which of the limits acts decides how errors go on.
          eEnter := if enter == wanted then eLeave + (o * dz * m₀).float * (uz + e₁ / m₀.float) + eo * (dz * m₀).float
            else if enter == most₁ then 0.3 * e₁ + u * enter.float
            else if enter == 0 then 0 else e₁ + eLeave + 4 * u * (m₀.float + up[k]!.float)
          if enter == most₁ then most30 := most30 + 1
          if enter == most₂ then updraught := updraught + 1
        let below := m₀ + enter - leave
        -- At the limit by the updraught the errors before it cancel.
        let eBelow := if enter != 0 && enter == dec 0.75 * up[k]! - (m₀ - leave) then
            6 * u * (m₀.float + up[k]!.float)
          else if enter == 0 then e₁ + eLeave + 2 * u * m₀.float
          else e₁ * (1 + (enter / m₀).float) + (eEnter - (enter / m₀).float * e₁).abs + eLeave + 4 * u * m₀.float
        let divisor := most (dec 1e-8) below
        -- `blended`.
        let sEnv := cp * th[k - 1]! + gh[k - 1]!
        let sOwn := cp * T[k - 1]! + gh[k - 1]!
        let t := ((S[k - 1]! + sEnv * enter - sOwn * leave) / divisor - gh[k]!) / cp
        let v := (Q[k - 1]! + qh[k - 1]! * enter - q[k - 1]! * leave) / divisor
        let w := (enter / divisor).float
        let ew := if enter == 0 then 0 else w * ((eEnter + eBelow) / below.float + (eEnter / enter.float))
        let et := (1 - w) * eT[k - 1]! + (th[k - 1]! - T[k - 1]!).float.abs * ew + 40 * u * (T[k - 1]!.float + 75)
        let ev := (1 - w) * eq[k - 1]! + (qh[k - 1]! - q[k - 1]!).float.abs * ew + 20 * u * v.float
        -- `evaporate`.
        let (z, _) := surplus r e₀ ph[k]! Lv Ls t v
        let mut (t', v', et', ev') := (t, v, et, ev)
        if z < 0 then
          let (t₁, v₁) := (t + latent Lv Ls t * z, v - z)
          let (z₁, s, n) := surplus r e₀ ph[k]! Lv Ls t₁ v₁
          t' := t₁ + latent Lv Ls t₁ * z₁
          v' := v₁ - z₁
          -- Temperature plus latent heat keeps its error. The air is close to saturation, so this error divides between
          -- the two in a fixed ratio, here with 5 % to spare.
          let L := (latent Lv Ls t₁).float
          let eh := et + L * ev + 400 * u
          et' := 1.05 * eh / n + L * 120 * u * s
          ev' := 1.05 * eh * (1 - 1 / n) / L + 120 * u * s
        let gain := v' - v
        let eGain := ev + ev' + 2 * u * v.float
        -- The buoyancy.
        let load := if 0 < rain && 0 < up[k]! then t' * rain / up[k]! else 0
        let b := t' * (1 + r * v') - th[k]! * (1 + r * qh[k]!) - load
        let eb := 1.1 * et' + 0.61 * t'.float * ev' + 12 * u * t'.float + load.float *
          ((if 0 < rain then eRain / rain.float else 0) + 4 * u)
        let ends := (0 : Fix) ≤ b || rain ≤ below * gain
        if (0 : Fix) ≤ b then light := light + 1 else if rain ≤ below * gain then dry := dry + 1
        let m' := if ends then 0 else below
        let b := if ends then 0 else b
        let eb := if ends then 0 else eb
        let em' := if ends then 0 else eBelow
        let s' := cp * t' + gh[k]!
        T := T.set! k t'; q := q.set! k v'; m := m.set! k m'
        S := S.set! k (s' * m'); Q := Q.set! k (v' * m')
        eT := eT.set! k et'; eq := eq.set! k ev'; em := em.set! k em'
        eS := eS.set! k (m'.float * (cp.float * et' + 6 * u * s'.float) + s'.float * em')
        eQ := eQ.set! k (m'.float * ev' + v'.float * em' + 2 * u * (v' * m').float)
        -- `PDMFDP` is stored one level higher.
        taken := taken.set! (k - 1) (-(m' * gain))
        let eTake := m'.float * eGain + gain.float * em' + 2 * u * (m' * gain).float
        eTaken := eTaken.set! (k - 1) eTake
        rain := rain - m' * gain
        eRain := eRain + eTake + u * rain.float
        -- What the buoyancy takes up at the next level.
        let dz' := geo[k - 1]! - geo[k]!
        let uz' := u * (8 + 3 * (geo[k - 1]!.float / dz'.float))
        let y := least (b / th[k]!) 0
        let ey := eb / th[k]!.float + 2 * u * y.float.abs
        let add := -(y * dz')
        let eAdd := dz'.float * ey + add.float * uz'
        sum := sum + add; eSum := eSum + eAdd + u * sum.float
        let denominator := 1 + sum
        o := -(g * y) / 2 / denominator
        eo := g.float / 2 / denominator.float * ey + o.float * (eSum / denominator.float + 8 * u)
        left := left.set! k leave; eLeft := eLeft.set! k eLeave
        -- Kinetic energy.
        let work := add / 3
        let (x, ex) := if 0 < enter then (enter, eEnter) else (leave, eLeave)
        let drag := least 1 ((1 + dec (3 / 8) * dec 0.506 / dec 0.2) * x / most (dec 1e-8) m₀)
        let eDrag := drag.float * ((if x == 0 then 0 else ex / x.float) + e₁ / m₀.float + 10 * u)
        let e := most 0 ((kin[k - 1]! * (1 - drag) + work) / (1 + drag))
        kin := kin.set! k e
        let n := (1 + drag).float
        eKin := eKin.set! k ((eKin[k - 1]! * (1 - drag).float + eAdd) / n
          + eDrag * (2 * kin[k - 1]!.float + work.float) / (n * n) + 14 * u * (kin[k - 1]!.float + work.float))
        if k + 1 == layers && !ends then ground := ground + 1
    -- The buoyancy is a small difference of temperatures. It decides how much air enters, so rounding errors grow.
    let loose := 1e-8
    let compare (name text : String) (sign : ℚ) (want : Array Fix) (e : Array Float) := do
      check rows path "CUDDRAFN" text (← d.values path name c 0 layers)
        (want.map fun x => sign * x.toRat) (e[·]!) loose
    compare "mfd" "mass flux" (-1) m em
    compare "td" "temperature" 1 T eT
    compare "qd" "humidity" 1 q eq
    compare "mfds" "flux of dry static energy" (-1) S eS
    compare "mfdq" "flux of vapour" (-1) Q eQ
    compare "dmfdp" "evaporation" 1 taken eTaken
    compare "rate" "air that leaves" 1 left eLeft
    compare "kin" "kinetic energy" 1 kin eKin
    check rows path "CUDDRAFN" "precipitation left" (← d.values path "rain" c 0 1) #[rain.toRat] (fun _ => eRain) loose
  IO.println s!"{levels} levels of 36 downdraughts. {ground} reach the ground. {light} end because they are not heavier \
    than the air around them, and {dry} because too little precipitation is left. At {most30} levels they take up 30 % \
    of their mass, and at {updraught} levels the updraught limits them. {late} start in the lowest \
    part, where their mass flux then stays the same.\n"

def main (args : List String) : IO UInt32 := compareAll compareFile args

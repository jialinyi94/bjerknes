module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Explicit wind tendency

`GP_TNDLAGADIAB_UV` (`arpifs/adiab/`, CY48R1.1) at one point: pressure gradient, Coriolis force and
friction near the model top.

* `kineticEnergy_tendency`: the Coriolis force does no work.
* `kineticEnergy_tendency_le`: the friction never adds energy.

By default this friction is off, `k = 0`. It needs `LRFRIC`, which is on for at most 91 levels, and
`LEGWWMS` off, but `LECMWF` turns that gravity-wave scheme on. When the friction is on, on the
unstretched sphere, it slows only the eastward wind, and `k` is zero below the top levels
(`SURAYFRIC`). `FSPGLH` applies a separate friction.

The program returns each tendency with and without the Coriolis term; `f = 0` is the second
(`PTNDU_NOC`). By default the step reads only the second, in `LATTEX`, which adds the Coriolis term
itself. The theorems are about the tendency at one moment, not about a time step.

`Gx`, `Gy` are `PSGRTL`, `PSGRTM` after the filter correction described in
`Bjerknes.Column.PressureGradient`, and `f` is the Coriolis parameter.
-/

@[expose] public section

namespace Bjerknes.Column

/-- Tendency of the eastward wind (`PTNDU`). -/
def eastwardTendency (k f Gx u v : ℝ) : ℝ := -Gx - k * u + f * v

/-- Tendency of the northward wind (`PTNDV`). -/
def northwardTendency (f Gy u : ℝ) : ℝ := -Gy - f * u

/-- **Rate of change of kinetic energy**: only the pressure gradient and the friction do work. -/
theorem kineticEnergy_tendency (k f Gx Gy u v : ℝ) :
    u * eastwardTendency k f Gx u v + v * northwardTendency f Gy u
      = -(u * Gx + v * Gy) - k * u ^ 2 := by
  rw [eastwardTendency, northwardTendency]
  ring

/-- With a friction coefficient that is not negative, kinetic energy grows at most by the work of the
pressure gradient. -/
theorem kineticEnergy_tendency_le {k : ℝ} (hk : 0 ≤ k) (f Gx Gy u v : ℝ) :
    u * eastwardTendency k f Gx u v + v * northwardTendency f Gy u ≤ -(u * Gx + v * Gy) := by
  rw [kineticEnergy_tendency]
  linarith [mul_nonneg hk (sq_nonneg u)]

end Bjerknes.Column

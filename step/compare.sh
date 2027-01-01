#!/usr/bin/env bash
# compare.sh DIR: compare the run that run.sh wrote into DIR with the definitions in Lean.
# Needs elan, Mathlib's build (`lake exe cache get`), and what vertical/build.sh needs.
set -euo pipefail
dir=$(cd "$1" && pwd)
cd "$(dirname "$0")/.."
# The levels and the matrix of the vertical integral, from the unmodified setup routines of the model.
bash vertical/build.sh "$dir/vertical"
"$dir/vertical/driver" 19 > "$dir/vertical.out"
lake build Bjerknes.Advection.DeparturePoint Bjerknes.Advection.MassCorrection Bjerknes.Advection.Update \
  Bjerknes.Column.Continuity Bjerknes.Column.PressureGradient Bjerknes.Dynamics.Pentadiagonal \
  Bjerknes.Numeric.Comparison Bjerknes.Numeric.FixedPoint
lake env lean --run step/DryStep.lean "$dir/vertical.out" "$dir"/srf0000000{1,2,3}00.0001 | tee "$dir/results.md"

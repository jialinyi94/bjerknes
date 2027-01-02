#!/usr/bin/env bash
# Repeat the comparisons of the convection scheme. Usage: convection/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl, objcopy and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash convection/build.sh "$work/build"
"$work/build/double/driver" "$work/convection.out"
"$work/build/double/fluxes" "$work/fluxes.out"
"$work/build/double/adjust" "$work/adjust.out"
"$work/build/double/halves" "$work/halves.out"
"$work/build/double/base" "$work/base.out"
"$work/build/double/ascent" "$work/ascent.out"
"$work/build/double/start" "$work/start.out"
"$work/build/double/descent" "$work/descent.out"
"$work/build/double/closure" "$work/closure.out" "$work/rest.out"
"$work/build/double/call" "$work/call.out"
lake build Bjerknes.Physics.{ConvectionTendency,ConvectiveMomentum,ConvectiveFluxes,ConvectivePrecipitation} \
  Bjerknes.Numeric.{Comparison,CloudFormulas,RunningError}
{
  lake env lean --run convection/Convection.lean "$work/convection.out"
  echo
  lake env lean --run convection/Fluxes.lean "$work/fluxes.out"
  echo
  lake env lean --run convection/Adjust.lean "$work/adjust.out"
  echo
  lake env lean --run convection/Halves.lean "$work/halves.out"
  echo
  lake env lean --run convection/Base.lean "$work/base.out"
  echo
  lake env lean --run convection/Ascent.lean "$work/ascent.out"
  echo
  lake env lean --run convection/Start.lean "$work/start.out"
  echo
  lake env lean --run convection/Descent.lean "$work/descent.out"
  echo
  lake env lean --run convection/Closure.lean "$work/closure.out"
  echo
  lake env lean --run convection/Rest.lean "$work/rest.out"
  echo
  lake env lean --run convection/Call.lean "$work/call.out"
} | tee "$work/results.md"

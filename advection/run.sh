#!/usr/bin/env bash
# Repeat the comparison of the interpolation routines. Usage: advection/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash advection/build.sh "$work/build"
for n in 19 60; do "$work/build/driver" "$n" > "$work/$n.out"; done
lake build Bjerknes.Advection.Search Bjerknes.Advection.Weno Bjerknes.Numeric.Comparison
lake env lean --run advection/Advection.lean "$work"/{19,60}.out | tee "$work/results.md"

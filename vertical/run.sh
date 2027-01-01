#!/usr/bin/env bash
# Repeat the comparison of the vertical setup. Usage: vertical/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), python3, curl, LAPACK and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash vertical/build.sh "$work/build"
for n in 2 5 19 31 60 137; do "$work/build/driver" "$n" > "$work/$n.out"; done
python3 vertical/reference.py "$work"/{2,5,19,31,60,137}.out | tee "$work/results.md"
lake build Bjerknes.Column.LayerCoefficients Bjerknes.Dynamics.SemiImplicitMatrix \
  Bjerknes.Numeric.Binary64 Bjerknes.Numeric.Bounds
echo | tee -a "$work/results.md"
lake env lean --run vertical/Operators.lean "$work"/{2,5,19,31,60,137}.out | tee -a "$work/results.md"

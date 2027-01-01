#!/usr/bin/env bash
# Repeat the comparison of the semi-implicit solver. Usage: solver/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash solver/build.sh "$work/build"
files=()
# The second time step is far too long for a forecast. It makes the coupling strong.
for n in 1 2 5 21; do
  for dt in 2700 40000; do
    "$work/build/driver" "$n" "$dt" > "$work/$n-$dt.out"
    files+=("$work/$n-$dt.out")
  done
done
lake build Bjerknes.Dynamics.Pentadiagonal Bjerknes.Numeric.Comparison
lake env lean --run solver/Solver.lean "${files[@]}" | tee "$work/results.md"

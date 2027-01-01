#!/usr/bin/env bash
# Repeat the comparison of the coupling. Usage: coupling/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash coupling/build.sh "$work/build"
"$work/build/double/driver" "$work/build/data" "$work/coupling.out"
lake build Bjerknes.Physics.Coupling Bjerknes.Numeric.Comparison Bjerknes.Numeric.CloudFormulas
lake env lean --run coupling/Coupling.lean "$work/coupling.out" | tee "$work/results.md"

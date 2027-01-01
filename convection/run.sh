#!/usr/bin/env bash
# Repeat the comparison of the convection tendencies. Usage: convection/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash convection/build.sh "$work/build"
"$work/build/double/driver" "$work/convection.out"
lake build Bjerknes.Physics.ConvectionTendency Bjerknes.Numeric.Comparison Bjerknes.Numeric.CloudFormulas
lake env lean --run convection/Convection.lean "$work/convection.out" | tee "$work/results.md"

#!/usr/bin/env bash
# Repeat the comparison of the mixing of the wind. Usage: turbulence/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash turbulence/build.sh "$work/build"
"$work/build/double/driver" "$work/turbulence.out"
lake build Bjerknes.Numeric.{Comparison,RunningError}
lake env lean --run turbulence/Turbulence.lean "$work/turbulence.out" | tee "$work/results.md"

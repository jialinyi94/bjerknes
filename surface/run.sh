#!/usr/bin/env bash
# Repeat the comparison of the surface scheme. Usage: surface/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash surface/build.sh "$work/build"
"$work/build/double/balance" "$work/balance.out"
lake build Bjerknes.Numeric.{Comparison,RunningError}
lake env lean --run surface/Balance.lean "$work/balance.out" | tee "$work/results.md"

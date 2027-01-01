#!/usr/bin/env bash
# Repeat the comparison of the limiter and the solver in CLOUDSC. Usage: cloudsc/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash cloudsc/build.sh "$work/build"
"$work/build/double/driver" "$work/build/data" "$work/cloudsc.out"
lake build Bjerknes.Physics.CloudLimiter Bjerknes.Physics.CloudSolver Bjerknes.Numeric.Comparison
lake env lean --run cloudsc/Cloudsc.lean "$work/cloudsc.out" | tee "$work/results.md"

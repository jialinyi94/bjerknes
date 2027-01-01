#!/usr/bin/env bash
# Repeat the comparison of the cloud routines. Usage: cloud/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash cloud/build.sh "$work/build"
mkdir -p "$work/double" "$work/single"
"$work/build/double/driver" "$work/build/data" "$work/double" compare
"$work/build/single/driver" "$work/build/data" "$work/single"
lake build Bjerknes.Physics.HumidityBorrowing Bjerknes.Numeric.Comparison Bjerknes.Numeric.CloudFormulas
lake env lean --run cloud/Cloud.lean "$work/double/cloud.out" | tee "$work/results.md"

#!/usr/bin/env bash
# Repeat the comparison of the spectral transform. Usage: transform/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), and what build.sh needs.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash transform/build.sh "$work/build"
files=()
# The last grid has one row more than the truncation, which is the least that the theorems allow.
for case in "5 8" "21 32" "31 32"; do
  read -r truncation rows <<< "$case"
  file=$work/$truncation-$rows.out
  "$work/build/build-driver/driver" "$truncation" "$rows" > "$file"
  files+=("$file")
done
lake build Bjerknes.Numeric.Comparison Bjerknes.Numeric.FixedPoint
lake env lean --run transform/Transform.lean "${files[@]}" | tee "$work/results.md"

#!/usr/bin/env bash
# Repeat the comparison between OpenIFS and Lean. Usage: compare/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), python3, curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash compare/fortran/build.sh "$work/build"
rm -rf "$work/cases"
python3 compare/make_cases.py "$work/cases"
for f in "$work"/cases/*.in; do
  "$work/build/driver" < "$f" > "${f%.in}.out"
done
lake build Bjerknes.Column.Enclosure Bjerknes.Numeric.Binary64
lake env lean --run compare/Compare.lean "$work"/cases/*.in | tee "$work/results.md"

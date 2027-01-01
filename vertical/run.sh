#!/usr/bin/env bash
# Repeat the comparison of the vertical setup. Usage: vertical/run.sh WORK_DIR
# Needs python3, curl, LAPACK and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")"
bash build.sh "$work/build"
for n in 2 5 19 31 60 137; do "$work/build/driver" "$n" > "$work/$n.out"; done
python3 reference.py "$work"/{2,5,19,31,60,137}.out | tee "$work/results.md"

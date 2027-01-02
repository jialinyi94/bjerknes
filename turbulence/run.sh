#!/usr/bin/env bash
# Repeat the comparisons of the turbulence scheme. Usage: turbulence/run.sh WORK_DIR
# Needs elan, Mathlib's build (`lake exe cache get`), curl and gfortran.
set -euo pipefail
work=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/.."
bash turbulence/build.sh "$work/build"
"$work/build/double/driver" "$work/turbulence.out"
"$work/build/double/profiles" "$work/profiles.out"
"$work/build/double/strength" "$work/strength.out"
"$work/build/double/heat" "$work/heat.out"
"$work/build/double/updraught" "$work/updraught.out"
lake build Bjerknes.Numeric.{Comparison,RunningError}
{
  lake env lean --run turbulence/Turbulence.lean "$work/turbulence.out"
  echo
  lake env lean --run turbulence/Profiles.lean "$work/profiles.out"
  echo
  lake env lean --run turbulence/Strength.lean "$work/strength.out"
  echo
  lake env lean --run turbulence/Heat.lean "$work/heat.out"
  echo
  lake env lean --run turbulence/Updraught.lean "$work/updraught.out"
} | tee "$work/results.md"

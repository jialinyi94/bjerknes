#!/usr/bin/env bash
# Check every proof, every example and the axiom audit.
# Run `lake exe cache get` once beforehand to download Mathlib's build.
set -euo pipefail
cd "$(dirname "$0")"
# The audit sees only what Bjerknes.lean imports, so every library file must be there.
diff <(find Bjerknes -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | LC_ALL=C sort) \
  <(sed -n 's/^public import //p' Bjerknes.lean | LC_ALL=C sort) \
  || { echo "Bjerknes.lean does not import exactly the library files." >&2; exit 1; }
# Warnings are errors, so an unfinished proof (`sorry`) fails the check.
lake build --wfail Bjerknes BjerknesTest
echo "All checks passed."

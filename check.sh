#!/usr/bin/env bash
# Check every proof, every example and the axiom audit.
# Run `lake exe cache get` once beforehand to download Mathlib's build.
set -euo pipefail
cd "$(dirname "$0")"
# Warnings are errors, so an unfinished proof (`sorry`) fails the check.
lake build --wfail Bjerknes BjerknesTest
echo "All checks passed."

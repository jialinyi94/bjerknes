#!/usr/bin/env bash
# Fetch the semi-implicit solver of OpenIFS at a pinned commit, check it, and compile it unmodified
# with our driver. Usage: build.sh OUTPUT_DIR
# Needs curl, sha256sum and gfortran (set FC to use another compiler name).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
fc=${FC:-gfortran}
command -v "$fc" >/dev/null || { echo "$fc not found" >&2; exit 1; }
commit=91bac08fda7c75d984332f480a5f3babf5d47299
base=https://raw.githubusercontent.com/ecmwf-ifs/openifs/$commit/ifs-source
list=$here/openifs.sha256

while read -r _ file; do
  mkdir -p "$out/src/$(dirname "$file")"
  curl -sSfL --retry 3 "$base/$file" -o "$out/src/$file"
done < "$list"
(cd "$out/src" && sha256sum --check --strict --quiet "$list")

cd "$out"
"$fc" --version | head -n 1
"$fc" -O2 -ffree-line-length-none -I "$here" -I src/algor/interface -o driver \
  src/contrib/fiat/src/parkind/parkind1.F90 "$here/standins.F90" \
  src/algor/external/linalg/simplico.F90 src/arpifs/adiab/spcimpf{init,solve,post}.F90 "$here/driver.F90"
echo "Built $out/driver"

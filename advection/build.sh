#!/usr/bin/env bash
# Fetch the interpolation routines of OpenIFS at a pinned commit, check them, and compile them unmodified with our
# driver. Usage: build.sh OUTPUT_DIR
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
# OpenIFS generates one interface file per routine. Empty ones are enough here.
mkdir -p include
for f in $(grep -rhoE '[a-z0-9_]+\.intfb\.h' src | sort -u); do : > "include/$f"; done
a=$out/src/arpifs
"$fc" --version | head -n 1
"$fc" -O2 -ffree-line-length-none -I include -o driver \
  src/contrib/fiat/src/parkind/parkind1.F90 "$here/standins.F90" \
  "$a"/module/{intdyn_mod,yomdyn,yomdyna,yomhslmer,yomvsleta,yomvsplip,eint_mod}.F90 "$a/setup/sudefo_vv1.F90" \
  "$a"/interpol/{suhslmer,suvsleta,lascaw_cla,lascaw_clo,lascaw_vintw,lascaw}.F90 \
  "$a"/interpol/{laitli,laitri,laiddi,laitriqm3d,laminmaxint,laitri_weno}.F90 "$here/driver.F90"
echo "Built $out/driver"

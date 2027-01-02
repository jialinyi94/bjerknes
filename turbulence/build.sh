#!/usr/bin/env bash
# Fetch seven routines of the turbulence scheme of OpenIFS and four that they need at a pinned commit, check them, and
# compile them unmodified with our drivers, in double precision. Usage: build.sh OUTPUT_DIR
# Needs curl, sha256sum and gfortran (set FC to use another compiler name).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
fc=${FC:-gfortran}
command -v "$fc" >/dev/null || { echo "$fc not found" >&2; exit 1; }

raw=https://raw.githubusercontent.com/ecmwf-ifs/openifs/91bac08fda7c75d984332f480a5f3babf5d47299/ifs-source
while read -r _ file; do
  mkdir -p "$out/src/$(dirname "$file")"
  curl -sSfL --retry 3 "$raw/$file" -o "$out/src/$file"
done < "$here/openifs.sha256"
(cd "$out/src" && sha256sum --check --strict --quiet "$here/openifs.sha256")

cd "$out"
"$fc" --version | head -n 1
mkdir -p double
# The stand-ins of the cloud routines and the random numbers of the convection serve here too.
compile() {
  "$fc" -O2 -ffree-line-length-none -I "$here" -I "$here/../convection" -I src/arpifs/function -I src/surf/interface -J double -o "double/$1" src/contrib/fiat/src/parkind/parkind1.F90 \
    "$here/../cloud/standins.F90" "$here/../cloud/yoecldp.F90" "$here/standins.F90" \
    "$here/../convection/"{columns,air}.F90 "${@:2}" "$here/$1.F90"
  echo "Built $out/double/$1"
}
compile driver src/arpifs/phys_ec/{vdfdifm,vdfincr}.F90
compile profiles src/arpifs/phys_ec/{vdftofdc,vdfdpbl}.F90
compile strength src/arpifs/phys_ec/vdfexcu.F90
compile heat src/arpifs/phys_ec/vdfdifh.F90
compile updraught src/arpifs/phys_ec/{satur,cuadjtq,cuinin,cubasen,vdfhghtn,vdfexcu,vdfdifh}.F90

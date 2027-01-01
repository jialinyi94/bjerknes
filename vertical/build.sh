#!/usr/bin/env bash
# Fetch the vertical setup of OpenIFS at a pinned commit, check it, and compile it unmodified with
# our driver. Usage: build.sh OUTPUT_DIR
# Needs curl, sha256sum, LAPACK and gfortran (set FC to use another compiler name).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
shared=$here/../compare/fortran/standins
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

a=$out/src/arpifs
cd "$out"
# OpenIFS generates one interface file per routine. Empty ones are enough, except for verdisint.
mkdir -p include
for f in $(grep -rhoE '[a-z0-9_]+\.intfb\.h' src | sort -u) minv_8.h; do : > "include/$f"; done
cp "$here/verdisint.intfb.h" include/
"$fc" --version | head -n 1
# OpenIFS compiles minv twice, once per precision; here it is always double.
"$fc" -O2 -ffree-line-length-none -DFINITE_ELEMENTS -DMINV=MINV_8 -I include -I "$a/namelist" \
  -I src/algor/interface -o driver \
  src/contrib/fiat/src/parkind/parkind1.F90 "$shared/standins.F90" \
  "$a"/module/{yomcver,yomvert,yomdimv,intdyn_mod,suvfe_hlp,yomdyn}.F90 "$here/standins.F90" \
  "$a"/setup/{sudefo_vv1,suvert,suvertfe,sunh_vertfespline,suvertfeb}.F90 \
  "$a"/setup/suvfe_{oper_setup,knot,cpsplines,basis,implicitbc,matrix}.F90 \
  "$a"/utility/{verdisint,verint}.F90 "$a"/adiab/{gphpre,gpgeo,sitnu,sigam}.F90 \
  "$a"/setup/submat.F90 \
  src/algor/external/linalg/{minv_caller,minv}.F90 src/ifsaux/utilities/dsort.F \
  "$here/driver.F90" -llapack -lblas
echo "Built $out/driver"

#!/usr/bin/env bash
# Fetch sixteen routines of the convection scheme of OpenIFS at a pinned commit, check them, and compile them
# unmodified with our drivers, in double precision. Usage: build.sh OUTPUT_DIR
# Needs curl, sha256sum, objcopy and gfortran (set FC to use another compiler name).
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
# The stand-ins of the cloud routines serve here too.
compile() {
  "$fc" -O2 -ffree-line-length-none -I "$here" -I src/arpifs/function -J double -o "double/$1" \
    src/contrib/fiat/src/parkind/parkind1.F90 "$here/../cloud/standins.F90" "$here/../cloud/yoecldp.F90" \
    "$here"/{standins,columns,air}.F90 "${@:2}" "$here/$1.F90"
  echo "Built $out/double/$1"
}
compile driver src/arpifs/phys_ec/{cubidiag,cudtdqn,cududv}.F90
compile fluxes src/arpifs/phys_ec/cuflxn.F90
compile adjust src/arpifs/phys_ec/cuadjtq.F90
compile halves src/arpifs/phys_ec/{cuadjtq,cuinin}.F90
compile base src/arpifs/phys_ec/{cuadjtq,cuinin,cubasen}.F90
compile ascent src/arpifs/phys_ec/{cuadjtq,cuascn,cubasmcn,cuentr}.F90
compile start src/arpifs/phys_ec/{cuadjtq,cudlfsn}.F90
compile descent src/arpifs/phys_ec/{cuadjtq,cuddrafn}.F90
# closure.F90 has routines of its own between CUMASTRN and these seven, so the real ones get other names.
for routine in cubasen cuascn cudlfsn cuddrafn cuflxn cudtdqn cududv; do
  "$fc" -O2 -ffree-line-length-none -I "$here" -I src/arpifs/function -J double \
    -c "src/arpifs/phys_ec/$routine.F90" -o "double/$routine.o"
  objcopy --redefine-sym "${routine}_=real_${routine}_" "double/$routine.o"
done
compile closure "$here/record.F90" src/arpifs/phys_ec/{cuadjtq,cuinin,cubasmcn,cuentr,cubidiag,cumastrn}.F90 \
  double/{cubasen,cuascn,cudlfsn,cuddrafn,cuflxn,cudtdqn,cududv}.o
# And call.F90 has one between CUCALLN and CUMASTRN.
"$fc" -O2 -ffree-line-length-none -I "$here" -I src/arpifs/function -J double \
  -c src/arpifs/phys_ec/cumastrn.F90 -o double/cumastrn.o
objcopy --redefine-sym cumastrn_=real_cumastrn_ double/cumastrn.o
compile call "$here/record.F90" double/cumastrn.o \
  src/arpifs/phys_ec/{satur,cuccdia,cucalln,cuadjtq,cuinin,cubasen,cuascn,cubasmcn,cuentr,cudlfsn,cuddrafn,cuflxn,cubidiag,cudtdqn,cududv}.F90

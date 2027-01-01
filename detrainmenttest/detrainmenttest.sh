#!/usr/bin/env bash
# Test a change of CUMASTRN: where the estimated humidity after convection is negative, the detrained condensate is reduced,
# not increased (cumastrn-detrainment.patch). Usage: detrainmenttest/detrainmenttest.sh WORK_DIR
# The convection routines are fetched in two versions, from the main branch of ecmwf-ifs/openifs and 48r1.1, and each is
# compiled as it is and with the change, in double and in single precision. Each of these is built a second time with one
# more line in CUMASTRN, which writes the detrainment and the size of its change; that must not change the results.
# Needs curl, sha256sum, patch, python3 and gfortran.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
fetch() { # URL LIST DIR
  while read -r _ file; do
    mkdir -p "$3/$(dirname "$file")"
    curl -sSfL --retry 3 "$1/$file" -o "$3/$file"
  done < "$2"
  (cd "$3" && sha256sum --check --strict --quiet "$2")
}
raw=https://raw.githubusercontent.com/ecmwf-ifs
fetch "$raw/openifs/07fc563ae74fed66079adbd81e6bcd357d8f7853/ifs-source" "$here/main.sha256" "$out/main"
fetch "$raw/openifs/91bac08fda7c75d984332f480a5f3babf5d47299/ifs-source" "$here/48r1.1.sha256" "$out/48r1.1"
fetch "$raw/dwarf-p-cloudsc/f7ba9f85ebd91c710496c680db037f3d46f8e82b" "$here/levels.sha256" "$out"
cd "$out"
gfortran --version | head -n 1
below=(satur cuadjtq cuadjtqs cubidiag cuinin cubasmcn cuentr cubasen cuascn cudlfsn cuddrafn cuflxn cudtdqn cududv cuctracer)
line='        WRITE(79) REAL([REAL(JL,JPRB), REAL(JK,JPRB), PLUDE(JL,JK), ZFAC], KIND(1.0D0))'
for version in main 48r1.1; do
  mkdir -p "changed/$version/ifs-source/arpifs/phys_ec" "interfaces/$version"
  original=$version/arpifs/phys_ec/cumastrn.F90
  changed=changed/$version/ifs-source/arpifs/phys_ec/cumastrn.F90
  cp "$original" "$changed"
  echo "== $version"
  patch --no-backup-if-mismatch -d "changed/$version" -p1 < "$here/cumastrn-detrainment.patch"
  diff "$original" "$changed" || true
  [ "$(diff "$original" "$changed" | grep -c '^[<>]')" = 7 ]
  python3 -I "$here/interfaces.py" "$version/arpifs/phys_ec" "interfaces/$version" cumastrn "${below[@]}"
  echo 'interface; subroutine abor1(c); character(len=*) :: c; end subroutine; end interface' > "interfaces/$version/abor1.intfb.h"
done
# One version in one precision: build the four programs, run them on the same columns, compare.
compare() { # VERSION PRECISION
  local version=$1 precision=$2 dir=$1-$2 v w step f
  local original=$version/arpifs/phys_ec/cumastrn.F90 changed=changed/$version/ifs-source/arpifs/phys_ec/cumastrn.F90
  local flags=(-cpp -O2 -ffree-line-length-none -I "interfaces/$version" -I "$version/arpifs/function") files=()
  if [ "$precision" = single ]; then flags+=(-DPARKIND1_SINGLE); fi
  if [ "$version" = main ]; then flags+=(-DNEWER); fi
  for f in "${below[@]}"; do files+=("$version/arpifs/phys_ec/$f.F90"); done
  for v in original changed original-recorded changed-recorded; do
    mkdir -p "$dir/$v"
    w=${v%-recorded}
    cp "${!w}" "$dir/$v/cumastrn.F90"
    if [ "$v" != "$w" ]; then
      sed -i "s/^ *ZFAC=MIN(-(PQEN(JL,JK)+ZMFA)\/ZDZ,PLUDE(JL,JK)) *$/&\n$line/" "$dir/$v/cumastrn.F90"
      [ "$(grep -c 'WRITE(79)' "$dir/$v/cumastrn.F90")" = 1 ]
    fi
    gfortran "${flags[@]}" -J "$dir/$v" -o "$dir/$v/driver" "$version/contrib/fiat/src/parkind/parkind1.F90" \
      "$here/standins.F90" "${files[@]}" "$dir/$v/cumastrn.F90" "$here/driver.F90"
  done
  for step in 450 900 1800 3600; do
    for v in original changed original-recorded changed-recorded; do
      "$dir/$v/driver" data/input_PAPH.dat "$sets" "$step" "$dir/$v.bin" "$dir/$v.rec"
    done
    for w in original changed; do
      cmp "$dir/$w.bin" "$dir/$w-recorded.bin"
      [ "$(stat -c %s "$dir/$w.rec")" = "$((sets * 32))" ]
    done
    cmp "$dir/original-recorded.rec" "$dir/changed-recorded.rec"
    python3 -I "$here/detrainmenttest.py" run "$version" "$precision" "$step" "$dir/original.bin" "$dir/changed.bin" \
      "$dir/original-recorded.rec"
    rm -- "$dir"/*.bin "$dir"/*.rec
  done
}
sets=${SETS:-50}
pids=()
for version in main 48r1.1; do
  for precision in double single; do
    (set -e; compare "$version" "$precision" > "rows-$version-$precision.txt") &
    pids+=($!)
  done
done
for pid in "${pids[@]}"; do wait "$pid"; done
cat rows-{main,48r1.1}-{double,single}.txt > rows.txt
python3 -I "$here/detrainmenttest.py" report rows.txt | tee detrainmenttest.md

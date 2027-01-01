#!/usr/bin/env bash
# Test a change of CLOUDSC: the collection of rain by snow and by ice is divided by the air density, not multiplied
# (cloudsc-accretion.patch). Usage: accretiontest/accretiontest.sh WORK_DIR
# The routine is fetched in two versions, from the main branch of ecmwf-ifs/openifs and 48r1.1, and each is compiled as it
# is and with the change, in double and in single precision. Each of these is built a second time with one more line, which
# writes the collected rain and what it is computed from; that must not change the results.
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
fetch "$raw/openifs/91bac08fda7c75d984332f480a5f3babf5d47299/ifs-source" "$here/../cloudsc/openifs.sha256" "$out/48r1.1"
fetch "$raw/dwarf-p-cloudsc/f7ba9f85ebd91c710496c680db037f3d46f8e82b" "$here/../cloudsc/data.sha256" "$out"
cd "$out"
gfortran --version | head -n 1
python3 -I "$here/standins.py" "$here/../cloud/standins.F90" standins.F90
# The stand-ins for the rest, without the module that writes from inside the routine.
sed '/^module recorder$/,/^end module recorder$/d' "$here/../cloudsc/standins.F90" > more.F90
# Interfaces that the model generates; these two routines need none.
touch posnam.intfb.h abor1.intfb.h
line='      WRITE(79) REAL([ZRHO, ZCOVPTOT, ZRAINCLD, ZSNOWCLD, ZICECLD, ZFALLSPEED(:,NCLDQR), ZFALLSPEED(:,NCLDQS), \&\n      \& ZFALLSPEED(:,NCLDQI), ZPSACR, ZPIACR], KIND(1.0D0))'
for version in main 48r1.1; do
  mkdir -p "changed/$version/ifs-source/arpifs/phys_ec"
  original=$version/arpifs/phys_ec/cloudsc.F90
  changed=changed/$version/ifs-source/arpifs/phys_ec/cloudsc.F90
  cp "$original" "$changed"
  echo "== $version"
  patch --no-backup-if-mismatch -d "changed/$version" -p1 < "$here/cloudsc-accretion.patch"
  diff "$original" "$changed" || true
  [ "$(diff "$original" "$changed" | grep -c '^>')" = 4 ]
  for precision in double single; do
    flags=(-O2 -ffree-line-length-none -I . -I "$here/../cloud" -I "$version/arpifs/function" -I "$version/arpifs/namelist")
    if [ "$precision" = single ]; then flags+=(-DPARKIND1_SINGLE); fi
    if [ "$version" = main ]; then flags+=(-DNEWER); fi
    for v in original changed original-recorded changed-recorded; do
      build=$version-$precision-$v; mkdir -p "$build"
      w=${v%-recorded}
      cp "${!w}" "$build/cloudsc.F90"
      if [ "$v" != "$w" ]; then
        sed -i "s/^ *ENDIF ! on IWARMRAIN > 1/$line\n&/" "$build/cloudsc.F90"
        grep -q 'WRITE(79)' "$build/cloudsc.F90"
      fi
      gfortran "${flags[@]}" -J "$build" -o "$build/driver" "$version/contrib/fiat/src/parkind/parkind1.F90" standins.F90 \
        "$version"/arpifs/{module/yoecldp,utility/fcgeneralized_gamma}.F90 more.F90 \
        "$version"/arpifs/phys_ec/{sucldp,cloud_supersatcheck}.F90 "$build/cloudsc.F90" "$here/driver.F90"
      for step in 3600 900; do
        "$build/driver" data "$build/out-$step.bin" "$step" "$build/record-$step.bin" 2> "$build/log-$step"
      done
    done
  done
done
python3 -I "$here/accretiontest.py" . | tee accretiontest.md

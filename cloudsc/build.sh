#!/usr/bin/env bash
# Fetch the cloud scheme of OpenIFS (CLOUDSC) and its setup (SUCLDP) at a pinned commit, and the state that comes with
# ecmwf-ifs/dwarf-p-cloudsc. Check both. Add calls to CLOUDSC that write arrays from inside it and, for one state, put
# made-up exchanges before the limiter. Change nothing else.
# Compile with our driver, in double precision. Usage: build.sh OUTPUT_DIR
# Needs curl, sha256sum and gfortran (set FC to use another compiler name).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
fc=${FC:-gfortran}
command -v "$fc" >/dev/null || { echo "$fc not found" >&2; exit 1; }

# fetch URL LIST DIR: download the files of LIST and check them.
fetch() {
  while read -r _ file; do
    mkdir -p "$3/$(dirname "$file")"
    curl -sSfL --retry 3 "$1/$file" -o "$3/$file"
  done < "$2"
  (cd "$3" && sha256sum --check --strict --quiet "$2")
}
raw=https://raw.githubusercontent.com/ecmwf-ifs
fetch "$raw/openifs/91bac08fda7c75d984332f480a5f3babf5d47299/ifs-source" "$here/openifs.sha256" "$out/src"
fetch "$raw/dwarf-p-cloudsc/f7ba9f85ebd91c710496c680db037f3d46f8e82b" "$here/data.sha256" "$out"

cd "$out"
"$fc" --version | head -n 1
mkdir -p double
# add MARK CALL...: after the one comment line that contains MARK, add the calls.
cp src/arpifs/phys_ec/cloudsc.F90 cloudsc.F90
add() {
  mark=$1; shift
  [ "$(grep -cF "$mark" cloudsc.F90)" = 1 ] || { echo "not found once: $mark" >&2; exit 1; }
  printf '%s !added\n' BLOCK 'USE RECORDER, ONLY : RECORD, MAKE_UP' "$@" 'END BLOCK' > added
  sed -i "/$mark/r added" cloudsc.F90
}
matrix() { echo "CALL RECORD('$1', JK, RESHAPE($2, (/KLON, NCLV*NCLV/)))"; }
add '! 5.2.1 Truncate explicit sinks' 'CALL MAKE_UP(ZSOLQA)' "CALL RECORD('q', JK, ZQX(:,JK,:))" "$(matrix A ZSOLQA)"
add '! 5.2.2 Solver' "$(matrix L ZSOLQA)" "CALL RECORD('order', JK, REAL(IORDER, JPRB))" "$(matrix B ZSOLQB)" \
  "CALL RECORD('fall', JK, ZFALLSINK)"
add '! Ensure no small values (including negatives)' "CALL RECORD('x', JK, ZQXN)"
add '! 5.3 Precipitation' "CALL RECORD('end', JK, ZQXN)"
# Without the added lines the file is the original.
grep -v '!added$' cloudsc.F90 | cmp - src/arpifs/phys_ec/cloudsc.F90
# Interfaces that the model generates; these two routines need none.
touch posnam.intfb.h abor1.intfb.h
"$fc" -O2 -ffree-line-length-none -I . -I "$here/../cloud" -I src/arpifs/function -I src/arpifs/namelist -J double \
  -o double/driver src/contrib/fiat/src/parkind/parkind1.F90 "$here"/{../cloud,.}/standins.F90 \
  src/arpifs/{module/yoecldp,utility/fcgeneralized_gamma}.F90 \
  src/arpifs/phys_ec/{sucldp,cloud_supersatcheck}.F90 cloudsc.F90 "$here/driver.F90"
echo "Built $out/double/driver"

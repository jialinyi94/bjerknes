#!/usr/bin/env bash
# Fetch some routines of the cloud scheme of OpenIFS at a pinned commit, and the state that comes with
# ecmwf-ifs/dwarf-p-cloudsc. Check both, and compile the routines unmodified with our driver, in double and in single
# precision. Usage: build.sh OUTPUT_DIR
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
for precision in double single; do
  mkdir -p "$precision"
  flags=(-O2 -ffree-line-length-none -I "$here" -I src/arpifs/function -J "$precision")
  if [ "$precision" = single ]; then flags+=(-DPARKIND1_SINGLE); fi
  "$fc" "${flags[@]}" -o "$precision/driver" src/contrib/fiat/src/parkind/parkind1.F90 "$here"/{standins,yoecldp}.F90 \
    src/arpifs/phys_ec/{satur,cloud_supersatcheck,cloud_satadj,qnegat}.F90 "$here/driver.F90"
done
echo "Built $out/double/driver and $out/single/driver"

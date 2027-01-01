#!/usr/bin/env bash
# Fetch the routines that couple the physics of OpenIFS to its dynamics at a pinned commit, and the state that comes
# with ecmwf-ifs/dwarf-p-cloudsc. Check both, and compile the routines unmodified with our driver, in double precision.
# Usage: build.sh OUTPUT_DIR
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
# Some stand-ins and the interface of CLOUD_SUPERSATCHECK are those of the cloud routines.
"$fc" -O2 -ffree-line-length-none -I "$here/../cloud" -I src/arpifs/function -J double -o double/driver \
  src/contrib/fiat/src/parkind/parkind1.F90 "$here"/../cloud/{standins,yoecldp}.F90 "$here/standins.F90" \
  src/arpifs/adiab/{gpmktend,gpaddslphy}.F90 \
  src/arpifs/phys_ec/{state_update,state_increment,cloud_supersatcheck,sltend}.F90 "$here/driver.F90"
echo "Built $out/double/driver"

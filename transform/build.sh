#!/usr/bin/env bash
# Fetch OpenIFS and ecbuild at pinned commits, build the transform library `ectrans` and its support library
# `fiat` unmodified in double precision, and link our driver. Usage: build.sh OUTPUT_DIR
# Needs git, cmake, gfortran, a C compiler and LAPACK. All sources come from GitHub.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)

fetch() { # NAME REPOSITORY COMMIT
  git init -q "$out/$1"
  git -C "$out/$1" fetch -q --depth 1 "https://github.com/$2.git" "$3"
  git -C "$out/$1" checkout -q FETCH_HEAD
}
fetch openifs ecmwf-ifs/openifs 91bac08fda7c75d984332f480a5f3babf5d47299
fetch ecbuild ecmwf/ecbuild 2db869774d6c8449ac5ef264a0c98e831ba82610 # 3.7.2, the version that OpenIFS names

# Only the targets that we need: fiat also has a program that needs MPI.
build() { # NAME SOURCE TARGETS OPTION...
  local name=$1 source=$2 targets=$3
  shift 3
  cmake -S "$source" -B "$out/build-$name" -DCMAKE_PREFIX_PATH="$out/build-fiat;$out/build-ectrans;$out/ecbuild" \
    -DCMAKE_BUILD_TYPE=Release -DENABLE_TESTS=OFF "$@"
  cmake --build "$out/build-$name" -j 4 --target $targets
}
contrib=$out/openifs/ifs-source/contrib
build fiat "$contrib/fiat" "fiat parkind_dp" -DENABLE_MPI=OFF -DENABLE_FCKIT=OFF
build ectrans "$contrib/ectrans" trans_dp -DENABLE_MPI=OFF -DENABLE_SINGLE_PRECISION=OFF -DENABLE_FFTW=OFF \
  -DENABLE_MKL=OFF -DENABLE_TRANSI=OFF
build driver "$here" driver
gfortran --version | head -n 1
echo "Built $out/build-driver/driver"

#!/usr/bin/env bash
# build.sh DIR: download OpenIFS at the pinned commit into DIR and build the double-precision model.
# All sources come from GitHub. The model's own tests are switched off because they download ECMWF data.
set -euo pipefail
commit=91bac08fda7c75d984332f480a5f3babf5d47299
mkdir -p "$1"
cd "$1"
git init -q
git fetch -q --depth 1 https://github.com/ecmwf-ifs/openifs.git "$commit"
git checkout -q FETCH_HEAD
./openifs-bundle create --threads=4 --shallow
./openifs-bundle build --threads=4 --openifs-only --without-single-precision --without-ifs-test \
  --cmake="ENABLE_TESTS=OFF"

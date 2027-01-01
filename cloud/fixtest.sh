#!/usr/bin/env bash
# Test a change of CLOUD_SATADJ: multiply the amounts that its last lines remove by ZQTMST, as CLOUDSC does.
# Usage: cloud/fixtest.sh WORK_DIR
# The routine is compiled three times: unmodified, with the change, and with the clean-up switched off. The last one only
# serves to find out at which points the clean-up acts.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/build.sh" "$1"
cd "$1"
routine=src/arpifs/phys_ec/cloud_satadj.F90
mkdir -p changed off
sed -E 's/^( *PTENDENCY_LOC_[LIQT]\(JL,JK\) = PTENDENCY_LOC_[LIQT]\(JL,JK\) [-+] (RALVDCP\*|RALSDCP\*)?Z[LI]_ADJ\(JL\))$/\1*ZQTMST/' \
  "$routine" > changed/cloud_satadj.F90
sed -E 's/^( *IF \(Z[LI]_ADJ\(JL\) < )0\.0_JPRB(\) THEN)$/\1-HUGE(1.0_JPRB)\2/' "$routine" > off/cloud_satadj.F90
for v in changed off; do
  echo "== $v"; diff "$routine" "$v/cloud_satadj.F90" || true
done
[ "$(diff "$routine" changed/cloud_satadj.F90 | grep -c '^>')" = 6 ]
[ "$(diff "$routine" off/cloud_satadj.F90 | grep -c '^>')" = 2 ]
for precision in double single; do
  flags=(-O2 -ffree-line-length-none -I "$here" -I src/arpifs/function)
  if [ "$precision" = single ]; then flags+=(-DPARKIND1_SINGLE); fi
  for v in original changed off; do
    out=$precision-$v; mkdir -p "$out"
    file=$v/cloud_satadj.F90; if [ "$v" = original ]; then file=$routine; fi
    gfortran "${flags[@]}" -J "$out" -o "$out/driver" src/contrib/fiat/src/parkind/parkind1.F90 "$here/standins.F90" \
      src/arpifs/phys_ec/{satur,cloud_supersatcheck,qnegat}.F90 "$file" "$here/driver.F90"
    "$out/driver" data "$out" 2> "$out/log"
  done
done
python3 -I "$here/fixtest.py" . | tee fixtest.md

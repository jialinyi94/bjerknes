#!/usr/bin/env bash
# run.sh OPENIFS DIR: run three dry steps of the model built in OPENIFS, writing everything into DIR.
# Three, because the first step has no previous state, so it does not use the default extrapolation, and the start is
# so smooth that the filter of the pressure gradient changes nothing until the third.
# The start is the baroclinic wave of DCMIP 2012 (case 4-1), which the model generates from formulas,
# so no data file is needed. The radiation settings only stop setup from reading gas tables and
# climatologies; radiation itself is off. Resolution T21 with 19 levels, whose coefficients are in the source.
set -euo pipefail
build=$1/build
names=$1/ifs-test/share/ifs_test/namelist
mkdir -p "$2"
cd "$2"
# History files and post-processing are set for step 99 only, which is never reached.
# NFRRES=1 writes a restart file after each step, with the state in full precision.
# The model stops if a namelist group is missing, so OpenIFS's own file with every group comes last.
cat > fort.4 <<'NML'
&NAMARG
  LECMWF=.TRUE., NCONF=1, CNMEXP='step', NSUPERSEDE=0,
/
&NAMDIM
  NDGLG=32, NDLON=64, NSMAX=21, NFLEVG=19, NIOLEVG=19, NPROMA=-24,
/
&NAMCT0
  N3DINI=2, NFRSDI=1, NFRGDI=1, LFDBOP=.FALSE., LREFOUT=.FALSE.,
  NFPOS=0, NFRHIS=1, NHISTS(0)=1, NHISTS(1)=99, NFRPOS=1, NPOSTS(0)=1, NPOSTS(1)=99,
/
&NAMDYNCORE
  CTEST_FAMILY='DCMIP12', NTESTCASE=41,
/
&NAMRIP0
  NINDAT=20160925, NSSSSS=0,
/
&NAMRIP
  CSTOP='t3', TSTEP=3600.0,
/
&NAMRES
  NFRRES=1,
/
&NAMGEM
  NHTYP=0,
/
&NAEPHY
  LEPHYS=.FALSE., LERADI=.FALSE.,
/
&NAERAD
  LRRTM=.FALSE., LSRTM=.FALSE., NMCICA=0, NAER=0, NAERMACC=0, LAER3D=.FALSE., LNEWAER=.FALSE.,
  LHVOLCA=.FALSE., NOZOCL=0, NGHGRAD=0,
/
&NAMGRIB
  NCYCLE=147,
/
&NAMPAR0
  NPROC=1, MP_TYPE=2, MBX_SIZE=1000000, NOUTPUT=1,
/
&NAMGFL
  YQ_NL%LGP=.TRUE., YQ_NL%LSP=.FALSE., YO3_NL%LGP=.FALSE.,
/
NML
cat "$names" >> fort.4
# DR_HOOK_OPT=prof writes drhook.prof.1, the list of routines called.
export DR_HOOK_OPT=prof DR_HOOK_PROFILE=drhook.prof DR_HOOK_PROFILE_LIMIT=-1
export OMP_NUM_THREADS=1 OMP_STACKSIZE=64M DR_HOOK=1 DR_HOOK_IGNORE_SIGNALS=0 TRACEBACK_LEVEL=2
export DATA=$PWD NUNDEFLD=-99999 IFS_CYCLE=48R1
export GRIB_DEFINITION_PATH=$build/share/eccodes/definitions
export GRIB_SAMPLES_PATH=$build/share/eccodes/ifs_samples/grib1_mlgrib2
ulimit -s unlimited
mpirun -np 1 "$build/bin/ifsMASTER.DP"
# A zero exit code is not enough: the log must show the state after each step and the normal end.
for n in 1 2 3; do grep -A3 "NORMS AT NSTEP CNT4 *$n\$" NODE.001_01; done
grep -F '*** END CNT0 ***' NODE.001_01

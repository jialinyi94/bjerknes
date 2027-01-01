# Interpolation routines of OpenIFS: recorded result

- **Fortran:** `suhslmer.F90`, `suvsleta.F90`, `lascaw.F90` with `lascaw_cla.F90`, `lascaw_clo.F90` and `lascaw_vintw.F90`, `laitli.F90`, `laitri.F90`, `laiddi.F90`, `laitriqm3d.F90`, `laminmaxint.F90` and `laitri_weno.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision, default options of `sudyn.F90` and `sudyna.F90`. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Advection.lean](Advection.lean) evaluates the definitions in `Bjerknes/Advection` on rational numbers, without rounding, on exactly the grid, fields and positions that the Fortran read. Only the strength of the temperature filter, which contains an exponential, is computed in the program itself, to about 40 digits.
- **Cases:** 19 levels from `sudefo_vv1.F90` and 60 synthetic levels; 12 random departure points for each arrival level, 948 in all; a grid of 8 rows with 20 to 32 points each; random temperatures from 200 to 300 K, and random mixing ratios from 0 to 0.02, half of them zero.
- **Repeat it:** `advection/run.sh WORK_DIR`. CI does so when these files change.

TABLE
Errors and estimates are divided by the largest value of each quantity. The estimate adds up the expected rounding errors; it is not proved. For `LAITRI_WENO` it is large where the values on the six levels vary little compared with their rounding errors and the power is two. The run fails if an error exceeds the estimate or an estimate exceeds 1e-9.

`LAITRI` ran without limiter, with the horizontal one and with both, `LAIDDI` without and with the horizontal one. `LAITRI_WENO` ran as the model uses it: for temperature with the filtered weights and the horizontal limiter, for water vapour with the ordinary weights and both limiters. The power is two in the uppermost 16 of 19 and 8 of 60 levels, and zero below.

**What it shows.** On these cases the routines compute what the definitions say, up to rounding. This includes the rows beyond the poles and the levels near the top and the bottom. The program that evaluates the definitions finds the row, the points and the level of each departure point by itself, and finds the same ones as `LASCAW`.

**What it does not show.** The departure points are random, not computed from a wind. The library does not define how `LASCAW` finds a point, so that routine does not count as matched. The standard pressures that set the strength of the filter are those for 1013.25 hPa at the surface, not those of the model's standard atmosphere. The surrounding modules are stand-ins written for this project. Single precision, the diffusive interpolation and other options that are off by default were not run.

# Interpolation routines of OpenIFS: recorded result

- **Fortran:** `suhslmer.F90`, `suvsleta.F90`, `lascaw.F90` with `lascaw_cla.F90`, `lascaw_clo.F90` and `lascaw_vintw.F90`, `laitli.F90`, `laitri.F90`, `laiddi.F90`, `laitriqm3d.F90`, `laminmaxint.F90` and `laitri_weno.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision, default options of `sudyn.F90` and `sudyna.F90`. `LAIDDI` runs on the arrival level of a field with many levels instead of on surface pressure. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Advection.lean](Advection.lean) evaluates the definitions in `Bjerknes/Advection` on rational numbers, without rounding, on exactly the grid, fields and positions that the Fortran read. The search for the points and levels uses the definitions in `Search.lean`, with 30 digits of `π`, and the weights and the default interpolation of each variable are those of `Update.lean`; `LAITRI` and `LAIDDI` with other limiters use `Interpolation.lean`. The program itself sets the power. It also computes the strength of the temperature filter, which contains an exponential, to about 40 digits; the definition `levelStrength` is not evaluated.
- **Cases:** 19 levels from `sudefo_vv1.F90` and 60 synthetic levels; 12 random departure points for each arrival level, 948 in all; a grid of 8 rows with 20 to 32 points each; random temperatures from 200 to 300 K, and random mixing ratios from 0 to 0.02, half of them zero.
- **Repeat it:** `advection/run.sh WORK_DIR`. CI does so when these files change.

2 files, all errors within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SUVSLETA` | table of levels | 1194 | 0 | 0 | 0 |
| `LASCAW` | level | 948 | 0 | 0 | 0 |
| `LASCAW` | choice near the boundaries | 948 | 0 | 0 | 0 |
| `LASCAW` | index of the first point | 3792 | 0 | 0 | 0 |
| `LASCAW` | the same at the arrival level | 3792 | 0 | 0 | 0 |
| `LASCAW` | distance in latitude | 948 | 1.27e-16 | 4.46e-16 | 2.85e-1 |
| `LASCAW` | distance in longitude | 3792 | 1.78e-15 | 7.11e-15 | 4.73e-1 |
| `LASCAW` | distance in the vertical | 948 | 8.57e-17 | 3.62e-16 | 2.37e-1 |
| `SUHSLMER, LASCAW_CLA` | weights in latitude | 2844 | 3.62e-16 | 1.78e-15 | 2.48e-1 |
| `LASCAW_CLO` | weights in longitude | 5688 | 9.09e-15 | 2.31e-13 | 2.30e-1 |
| `SUVSLETA, LASCAW_VINTW` | vertical weights | 8532 | 3.65e-16 | 6.50e-14 | 1.23e-1 |
| `SUVSLETA, LASCAW_VINTW` | filtered weights | 8532 | 3.97e-16 | 9.76e-14 | 8.72e-2 |
| `SUVSLETA, LASCAW` | weights of the three parts | 2844 | 6.37e-16 | 6.63e-15 | 1.10e-1 |
| `LAITLI` | temperature | 948 | 4.23e-16 | 1.50e-13 | 1.00e-2 |
| `LAITRI` | temperature, 3 limiters | 2844 | 6.88e-16 | 1.49e-13 | 1.25e-2 |
| `LAIDDI` | temperature, 2 limiters | 1896 | 5.82e-16 | 1.03e-13 | 1.77e-2 |
| `LAITRIQM3D` | mixing ratio | 948 | 1.73e-15 | 1.55e-13 | 2.17e-2 |
| `LAMINMAXINT` | smallest value | 948 | 0 | 0 | 0 |
| `LAMINMAXINT` | largest value | 948 | 0 | 0 | 0 |
| `LAITRI_WENO` | temperature | 948 | 3.48e-15 | 4.63e-10 | 1.14e-2 |
| `LAITRI_WENO` | mixing ratio | 948 | 1.83e-15 | 2.69e-10 | 1.72e-2 |
| `LASCAW` | level, trajectory | 948 | 0 | 0 | 0 |
| `LASCAW` | index of the first point, trajectory | 3792 | 0 | 0 | 0 |
| `LASCAW` | distance in latitude, trajectory | 948 | 1.27e-16 | 4.46e-16 | 2.85e-1 |
| `LASCAW` | distance in longitude, trajectory | 3792 | 1.78e-15 | 7.11e-15 | 4.73e-1 |
| `LASCAW` | distance in the vertical, trajectory | 948 | 8.57e-17 | 3.62e-16 | 2.37e-1 |

Errors and estimates are divided by the largest value of each quantity. The estimate adds up the expected rounding errors; it is not proved. For `LAITRI_WENO` it is large where the values on the six levels vary little compared with their rounding errors and the power is two. The run fails if an error exceeds the estimate or an estimate exceeds 1e-9.

`LAITRI` ran without limiter, with the horizontal one and with both, `LAIDDI` without and with the horizontal one. `LAITRI_WENO` ran as the model uses it: for temperature with the filtered weights and the horizontal limiter, for water vapour with the ordinary weights and both limiters. The power is two in the uppermost 16 of 19 and 8 of 60 levels, and zero below.

**What it shows.** On these cases the routines compute what the definitions say, up to rounding. This includes the rows beyond the poles and the levels near the top and the bottom. The search finds the same row, points and level for each departure point as `LASCAW`. This holds for both branches that the model uses by default, the one for the wind of the trajectory (`KWIS = 101`) and the one for all fields (`KWIS = 106`).

**What it does not show.** The departure points are random, not computed from a wind. The rows are equally spaced, not Gaussian, and lie in the middle of the range in which the first guess of the row works. So the run tests the row found, not the guess. That the guess works for Gaussian latitudes is proved in `Search.lean`. The standard pressures that set the strength of the filter are those for 1013.25 hPa at the surface, not those of the model's standard atmosphere. The surrounding modules are stand-ins written for this project. The driver fills the rows beyond the poles itself, so the run does not test how OpenIFS finds the points on the other side. The lower bound of the denominator in `LAITRI_WENO` never applies in double precision, so it is not tested either. Single precision, the diffusive interpolation and other options that are off by default were not run.

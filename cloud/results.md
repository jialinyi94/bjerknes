# Cloud routines of OpenIFS: recorded result

- **Fortran:** `satur.F90`, `cloud_supersatcheck.F90` and `qnegat.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **State:** the input of `ecmwf-ifs/dwarf-p-cloudsc` at `f7ba9f85ebd91c710496c680db037f3d46f8e82b`, a state of an older version of the model: 100 columns with 137 levels, time step 3600 s. Every fifth column is compared. File list: [data.sha256](data.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Cloud.lean](Cloud.lean) evaluates `repaired` with fractions, on exactly the numbers that the Fortran read. The definitions behind `SATUR` and `CLOUD_SUPERSATCHECK` contain the exponential function. For them the program repeats the formulas with 200 binary digits after the point.
- **Cases:** `SATUR` with the mixture of liquid and ice of the cloud scheme and with that of convection. `CLOUD_SUPERSATCHECK` with both ways to divide new cloud into liquid and ice, on three states: the one that the rates in the data lead to, the same 20 K warmer with five times the vapour, and the same with one and a half times the vapour. `QNEGAT` with rates that make the humidity of every third layer negative.
- **Repeat it:** `cloud/run.sh WORK_DIR`. CI does so when these files change.

The check for supersaturation acts at 0 points of the state from the model, 354 of the warmer and moister one, and 695 of the moister one, of 2740 each.

1 file, all errors within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SATUR` | humidity | 2740 | 4.25e-15 | 3.33e-14 | 1.47e-1 |
| `SATUR` | humidity, convection | 2740 | 4.25e-15 | 3.33e-14 | 1.47e-1 |
| `CLOUD_SUPERSATCHECK` | temperature | 16440 | 9.06e-14 | 1.36e-11 | 2.74e-2 |
| `CLOUD_SUPERSATCHECK` | vapour | 16440 | 9.06e-14 | 1.13e-11 | 2.91e-2 |
| `CLOUD_SUPERSATCHECK` | cloudy area | 16440 | 1.76e-15 | 2.45e-13 | 1.09e-2 |
| `CLOUD_SUPERSATCHECK` | liquid | 16440 | 9.06e-14 | 1.13e-11 | 1.86e-2 |
| `CLOUD_SUPERSATCHECK` | ice | 16440 | 4.27e-14 | 1.51e-12 | 2.91e-2 |
| `QNEGAT` | change of the rate | 2740 | 4.40e-16 | 3.12e-13 | 1.55e-3 |
| `QNEGAT` | flux | 2740 | 8.02e-16 | 3.45e-12 | 6.65e-3 |

Errors and estimates are divided by the largest value in the column. The estimates are multiples of the rounding error, chosen to be safe; they are not proved. The run fails if an error exceeds its estimate, or if a result is not exactly zero where the definition gives zero.

**What it shows.** On these cases the three routines compute what the definitions in Lean say, up to rounding.

**What it does not show.** Nothing proves that the program repeats the formulas of `Saturation.lean` and `SupersaturationCheck.lean` correctly. In the state from the model the check for supersaturation has nothing to do; where it acts, the state is made up. `SATUR` was not run for the simplified physics (`LDPHYLIN`). The surrounding modules are stand-ins written for this project.

The driver also runs `CLOUD_SATADJ`, and the workflow keeps the results in double and single precision. They are not compared with anything here.

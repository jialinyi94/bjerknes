# Coupling of physics and dynamics in OpenIFS: recorded result

- **Fortran:** `gpmktend.F90`, `state_increment.F90`, `state_update.F90`, `gpaddslphy.F90`, `sltend.F90` and `cloud_supersatcheck.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Coupling.lean](Coupling.lean) evaluates the definitions of `Bjerknes/Physics/Coupling.lean` with fractions, on exactly the numbers that the Fortran read. `SLTEND` also calls the check for supersaturation, which contains the exponential function. For it the program repeats the formulas with 200 binary digits after the point.
- **State:** the input that comes with `ecmwf-ifs/dwarf-p-cloudsc` at `f7ba9f85ebd91c710496c680db037f3d46f8e82b`: 100 columns with 137 levels, time step 3600 s. File list: [data.sha256](data.sha256). Every fifth column is compared. The data have no wind, no ozone and no rain; other fields take their place.
- **Rates:** the rates of change in the data, shared out with made-up factors among the dynamics, turbulence, convection and the saturation adjustment; and the heating by radiation. No process is computed: the rates that the model would get from each are given.
- **Three time steps:** each calls the routines in the order of the model: `GPADDSLPHY`, `GPMKTEND`, `STATE_INCREMENT` for four processes, `STATE_UPDATE`, `SLTEND`, and `STATE_INCREMENT` for what `SLTEND` returns. The model calls `STATE_UPDATE` between the processes too. The first step is the first of a forecast, where the slow part of the step before must not be used. Each of the others uses the slow part that `SLTEND` saved in the one before. All start from the state in the data. In the third the weight is 3/4 in place of the default 1/2, the air has one and a half times the vapour, and the highest 18 layers are at 165 K, so that there is supersaturation in layers where `SLTEND` must leave it.
- **Repeat it:** `coupling/run.sh WORK_DIR`. CI does so when these files change.

The check for supersaturation acts at 6, 21 and 785 points of the three time steps, of 2740 each. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `GPMKTEND` | rate of the dynamics | 82200 | 1.50e-16 | 4.44e-16 | 3.99e-1 |
| `STATE_INCREMENT` | sum of the rates | 82200 | 2.48e-16 | 6.77e-16 | 4.98e-1 |
| `STATE_UPDATE` | state | 82200 | 1.63e-16 | 2.32e-15 | 5.40e-1 |
| `GPADDSLPHY` | slow part, times the time step | 49320 | 1.08e-16 | 2.22e-16 | 4.99e-1 |
| `SLTEND` | slow part | 49320 | 4.47e-16 | 6.77e-15 | 4.29e-1 |
| `STATE_INCREMENT` | sum after `SLTEND` | 82200 | 1.11e-16 | 5.99e-16 | 4.99e-1 |
| `SLTEND` | added rate: wind | 16440 | 7.82e-16 | 4.57e-14 | 3.78e-2 |
| `SLTEND` | added rate: temperature | 8220 | 9.02e-15 | 1.06e-13 | 1.78e-1 |
| `SLTEND` | added rate: vapour | 8220 | 9.01e-15 | 9.62e-14 | 1.93e-1 |
| `SLTEND` | added rate: cloudy area | 8220 | 2.86e-15 | 3.37e-14 | 9.01e-2 |
| `SLTEND` | added rate: ozone | 8220 | 1.72e-16 | 3.76e-14 | 1.20e-2 |
| `SLTEND` | added rate: liquid | 8220 | 4.53e-15 | 1.86e-13 | 4.70e-2 |
| `SLTEND` | added rate: ice | 8220 | 1.13e-14 | 1.39e-13 | 1.95e-1 |
| `SLTEND` | added rate: rain and snow | 16440 | 0 | 0 | 0 |

Errors and estimates are divided by the largest value in the column, for the added rates by the largest in all columns and steps. The estimates are multiples of the rounding error, chosen to be safe; they are not proved. The run fails if an error exceeds its estimate. Where the check for supersaturation does not act, `SLTEND` adds exactly zero to liquid, ice, rain and snow, and in the first step to everything. There the estimate is zero too.

**What it shows.** On these cases the five routines compute what the definitions in Lean say, up to rounding, with the default choice of fields that are averaged along the trajectory: wind, temperature, vapour, cloudy area and ozone. We also tried 15 wrong formulas in the Lean program, such as exchanged weights or the saturation adjustment counted as slow. The comparison rejected each of them. For each variable we counted where leaving out one term would exceed the estimate: at more than 600 points for every term that is not zero by design.

**What it does not show.** In the first two steps the check for supersaturation acts at a few points only, so its use in `SLTEND` is tested mostly on the changed state of the third. The slow part is not interpolated to the departure point: here this is the arrival point. The interpolation is compared [separately](../advection/results.md). Averaging liquid, ice, rain and snow, which is off by default, was not run, and neither were the diagnostics of the cloud budget in `SLTEND`. Nothing proves that the program repeats the formulas of `SupersaturationCheck.lean` correctly. The surrounding modules are stand-ins written for this project.

# Dry steps of OpenIFS: recorded result

- **Fortran:** the whole model `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision, one task, built by [build.sh](build.sh) and run by [run.sh](run.sh): three dry steps of 3600 s at T21 on 32 rows of 64 points with 19 levels. The start is a baroclinic wave over sloping ground (DCMIP 2012, case 4-1) that the model makes from formulas. [check_state.py](check_state.py) confirms that the restart files hold the states whose norms the model prints.
- **Compiler:** GNU Fortran 13.3.0 on GitHub's `ubuntu-24.04` image, with the options of the model's own build.
- **Repeat it:** `step/build.sh OPENIFS`, `step/run.sh OPENIFS DIR`, `step/compare.sh DIR`. CI does so when these files or the library change.

[DryStep.lean](DryStep.lean) computes what the model computes in the second and the third step, each from the restart file of the step before, and compares it with the next restart file, at all 2048 points and 19 levels.

2 steps, all errors within the tolerance.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `INV_TRANS` | `u` | 77824 | 2.59e-15 | 1.00e-13 | 2.59e-2 |
| `INV_TRANS` | `v` | 77824 | 1.01e-15 | 1.00e-13 | 1.01e-2 |
| `LAVENT` | vertical wind | 77824 | 2.88e-15 | 1.00e-13 | 2.88e-2 |
| `LATTEX` | residual for `u` | 77824 | 6.86e-15 | 1.00e-13 | 6.86e-2 |
| `LATTEX` | residual for `v` | 77824 | 1.33e-14 | 1.00e-13 | 1.33e-1 |
| `LATTEX` | residual for temperature | 77824 | 1.99e-15 | 1.00e-13 | 1.99e-2 |
| `LATTES` | residual for pressure | 77824 | 1.70e-14 | 1.00e-13 | 1.70e-1 |
| `GPGRP` | pressure gradient, east | 77824 | 1.08e-15 | 1.00e-13 | 1.08e-2 |
| `GPGRP` | pressure gradient, north | 77824 | 1.53e-15 | 1.00e-13 | 1.53e-2 |
| `LARMES_XYZ` | longitude | 77824 | 3.97e-16 | 1.00e-13 | 3.97e-3 |
| `LARMES_XYZ` | latitude | 77824 | 1.95e-15 | 1.00e-13 | 1.95e-2 |
| `LARMES_XYZ` | vertical coordinate | 77824 | 1.32e-16 | 1.00e-13 | 1.32e-3 |

Errors are divided by the largest value of the quantity in the same step. The tolerance is the same for all quantities, 1e-13 of that value. It was chosen, not derived: nothing proves that the rounding errors of the Fortran stay below it.

## Grid-point terms

At the start of a step the model transforms the spectral state to the grid and computes the terms of its equations there. It keeps some of them for the next step and writes them into the restart file.

**What is compared.** The state passes through these definitions in turn: `Transform` in `Bjerknes/Numeric/FixedPoint.lean` for the transform to the grid; `thickness`, `levelDelta` and `fluxDivergence`, `surfacePressureTendency`, `verticalFlux`, `pressureVelocity` for the equation of continuity; `deltaCoefficient`, `geopotentialGradient` and `pressureGradient`; `siTemperature`, `siPressure` and `siGeopotential` for the implicit terms; and `etaVelocity`, `rateU`, `rateV`, `temperatureRate`, `pressureRate` and `residual`. The pressure gradient used in the equations for the wind is corrected with the filtered one of the step before. These definitions are evaluated themselves, on fractions, except those of the transform, the exponential function and `levelCorrection`, which contains a real power; for these the program repeats the formulas. The levels and the matrix of the vertical integral are read from the output of the unmodified setup routines ([vertical](../vertical/results.md)), not computed in Lean.

**Is every term tested?** We removed terms from the program one at a time and ran it again: the slope of the ground in the geopotential and in the equations for temperature and pressure, the vertical motion over high ground in the equation for temperature, the gradient of the layer coefficient, the implicit part of temperature, and the filter correction in each direction. Each time the comparison failed. For the filter correction this needs the third step. The initial state is so smooth that in the second step the correction is below the rounding error.

**What it does not show.** The Coriolis force cannot be seen in these numbers: without decentring it drops out of the residual, as `residual_coriolis` proves. The air is dry, so the gas constant is that of dry air everywhere. The fields that only the interpolation uses are not compared yet.

## Departure points

The model follows the air that arrives at each grid point back to where it was one step earlier, and stores the longitude, the latitude and the vertical coordinate of that point.

**What is compared.** The wind computed above is extrapolated with the wind of the step before, which is read from the restart file together with the previous departure points. Then come the start of the iteration and two iterations, each with a search and a linear interpolation. The search and the interpolation are the definitions of the library, evaluated on fractions: `tableSize`, `advance`, `rowBefore`, `column`, `levelBefore`, `mirrorRow`, `oppositePoint`, `pointWeights` and `trilinear`. The definitions `windVector`, `switch`, `extrapolate`, `verticalWind`, `startPoint`, `departureStep`, `lonOf` and `latOf` in `SphereWind.lean` and `DeparturePoint.lean` are about real numbers and cannot be evaluated. For these the program repeats the formulas with 200 binary digits; for the latitude it uses an arctangent instead of the arcsine. It also has its own loop for `levelTable`, and its own latitudes beyond the poles.

**Is every part tested?** Six changes to the program were tried, and the comparison failed each time: no extrapolation of the eastward wind, full extrapolation of the vertical wind in the two uppermost levels, one iteration instead of two, no shift by half a turn beyond the poles, always starting from the previous vertical coordinate, and a start moved by a thousandth of a radian.

**What it does not show.** The angles by which the wind is turned are not stored and not compared. The linear interpolation uses only one row beyond each pole. In the two uppermost levels the product of the present and the previous vertical wind is at most 1e-15 in absolute value at every point of both steps, so the share of the extrapolation is always about 0.88; a share near zero or one never occurs. The first step of a run, which has no previous state, is not compared.

## Not compared yet

The new state: the other interpolations, the mass correction, the implicit solve and the diffusion. Only one resolution, one initial state and two steps were run.

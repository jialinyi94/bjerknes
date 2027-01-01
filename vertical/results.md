# Vertical setup of OpenIFS: recorded result

- **Fortran:** the vertical setup from `suvert.F90` down to the spline routines, then `gphpre.F90` and `gpgeo.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision, default settings as `SUCVER_GEOM` sets them for `LECMWF=.TRUE.` (so `LVERTFE=.TRUE.`). File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, with LAPACK, on GitHub's `ubuntu-24.04` image.
- **Reference:** [reference.py](reference.py), which builds the same operator independently with 60 digits, following the steps in `Bjerknes/Column/TwoLevels.lean` for any number of layers.
- **Repeat it:** `vertical/run.sh WORK_DIR`. CI does so when these files change.

## Agreement

| Quantity | Largest relative difference |
|---|---|
| half levels in eta | 1.9e-16 |
| two layers: reference and Lean | 4.2e-57 |
| integral matrix | 1.2e-14 |
| `dela` | 6.4e-15 |
| `delb` | 8.1e-15 |
| `a_full` | 1.5e-14 |
| `b_full` | 9.9e-15 |
| full-level pressure | 1.0e-14 |
| `delta` | 4.9e-15 |
| geopotential | 1.8e-14 |

Differences are divided by the largest value of each quantity, over 2, 5, 19, 31, 60 and 137 layers. The last digits can differ between runs of the same code. The run fails above 1e-12. The two outer columns of the matrix are not compared; they only multiply zeros.

The reference takes the level coefficients, the half levels in eta and the temperatures from the program's output. It checks the half levels against their formula, and that the coefficients describe an atmosphere, but a plausible error in the level table would go unnoticed.

**What it shows.** On these cases the program computes the operator, the rescaled layer coefficients, the full-level pressure and the geopotential of our description up to rounding. With two layers the reference equals the matrix proved in Lean. For more layers the reference is an ordinary program, and the Lean definition of the matrix has not been evaluated numerically, so the routines that build the matrix are not counted as matched in the [progress table](../docs/openifs-map.md#5-progress).

## The routines that use the matrix, compared with Lean

[Operators.lean](Operators.lean) evaluates the Lean definitions with rational numbers, so without rounding, on exactly the numbers that each Fortran routine read. `sitnu.F90`, `sigam.F90` and `submat.F90` are unmodified too. Their reference column follows `susi.F90` and `sudyn.F90`: 350 K and 1000 hPa.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VERDISINT` | integral from the top | 520 | 1.65e-15 | 2.29e-12 | 4.09e-1 |
| `VERDISINT` | minus the integral to the surface | 520 | 1.84e-15 | 3.73e-12 | 2.13e-1 |
| `SUVFE_ADJUST_AB` | `VDELB` | 254 | 2.34e-16 | 1.57e-14 | 2.43e-1 |
| `SUVFE_ADJUST_AB` | `VBF` | 254 | 3.53e-16 | 3.10e-14 | 1.11e-1 |
| `SUVFE_ADJUST_AB` | `VDELA` | 254 | 1.70e-15 | 3.30e-13 | 4.97e-2 |
| `SUVFE_ADJUST_AB` | `VAF` | 254 | 3.72e-15 | 7.48e-13 | 4.03e-2 |
| `GPHPRE` | `PRESH` | 520 | 1.14e-16 | 2.22e-16 | 7.82e-1 |
| `GPHPRE` | `DELP` | 508 | 2.13e-16 | 3.28e-16 | 9.23e-1 |
| `GPHPRE` | `PRESF` | 508 | 5.77e-16 | 2.61e-14 | 1.86e-1 |
| `GPHPRE` | `LNPR` | 508 | 1.42e-16 | 2.22e-16 | 9.39e-1 |
| `GPHPRE` | `RTGR` | 508 | 1.36e-16 | 2.22e-16 | 8.12e-1 |
| `GPHPRE` | `ALPH` | 508 | 1.55e-16 | 3.33e-16 | 5.78e-1 |
| `GPGEO` | `PHI` | 520 | 2.12e-16 | 1.54e-14 | 6.03e-1 |
| `GPGEO` | `PHIF` | 508 | 1.89e-15 | 3.55e-14 | 1.46e-1 |
| `SITNU` | `PT` | 508 | 8.17e-16 | 3.13e-14 | 1.83e-1 |
| `SITNU` | `PSP` | 12 | 8.99e-15 | 3.07e-12 | 2.42e-1 |
| `SIGAM` | `PD` | 508 | 1.69e-15 | 7.77e-14 | 1.21e-1 |
| `SUBMAT` | `SIB` | 23720 | 2.06e-15 | 1.41e-13 | 1.03e-1 |

Errors and estimates are divided by the largest value in the same column. The estimate adds the largest possible rounding error of every operation, to first order. The run fails if one error exceeds its estimate, or if an estimate exceeds 1e-11.

- **Cases:** 2, 5, 19, 31, 60 and 137 layers. The layer coefficients of 19 and 31 layers are the code's own, the others are synthetic. `VERDISINT`, `GPGEO`, `SITNU` and `SIGAM` get two columns of input, one smooth and one that varies strongly from layer to layer. `GPHPRE` gets two surface pressures. `SUVFE_ADJUST_AB` and `SUBMAT` have one case for each set of levels.
- **Each routine alone:** what an earlier routine computed is taken as input, and so is the integral matrix. `GPHPRE` differs in two ways. `PRESF` is compared with the integral of the thicknesses, not with `VAF + VBF * ps`. `LNPR`, `RTGR` and `ALPH` take the routine's own `DELP`, `PRESF` and `PRESH`, which are checked separately.
- **`VERINT`** does the matrix product inside `VERDISINT`.
- **Not compared:** `RDELP` in `GPHPRE`, which is one over `DELP`, `VC` in `SUVFE_ADJUST_AB`, which this branch does not use, and `GPGEO` with a gas constant that varies between layers. The definition has one gas constant and puts the effect of moisture into the temperature.

## Level pressures lie inside their layers

Full-level pressure, from the program's own coefficients, lies strictly between the pressures at the two sides of its layer in all six cases. This is checked at surface pressures of 500 and 1100 hPa. Pressure is linear in surface pressure, so it holds everywhere between them. It is a check of these levels, not a general property: `Bjerknes/Column/LevelPressure.lean` has levels for which it fails.

The same file proves a sufficient condition on the thicknesses (`levelPressure_mem`): the influence of the other layers, with every term taken as positive, plus the difference between the program's half-level pressures and the sums of the thicknesses above, must be smaller than half the thickness of the layer. All six cases meet it at 500 and 1100 hPa. The table gives this total as a share of the half thickness, for the layer where it is largest. The run fails if it reaches 100 %.

| Layers | 500 hPa | 1100 hPa |
|---|---|---|
| 2 | 5.2 % | 14.1 % |
| 5 | 11.1 % | 25.9 % |
| 19 | 83.9 % | 79.6 % |
| 31 | 69.1 % | 50.8 % |
| 60 | 24.7 % | 24.7 % |
| 137 | 30.5 % | 30.5 % |

## The semi-implicit matrix

`Bjerknes/Dynamics/SemiImplicitMatrix.lean` proves that the semi-implicit system without the Coriolis terms has exactly one solution when every layer has a positive weight and the weighted form of the vertical matrix is not negative. `Bjerknes/Dynamics/ImplicitCoriolis.lean` proves the same with these terms, under the same condition. The table gives the smallest pivot in the elimination of that form, divided by its largest entry, for the reference surface pressure of 1000 hPa. The reference computes it with 60 digits. All weights and all pivots are positive, so the form is positive in all six cases. The run fails otherwise.

| Layers | Smallest pivot of the semi-implicit form |
|---|---|
| 2 | 5.9e-1 |
| 5 | 8.5e-2 |
| 19 | 9.4e-6 |
| 31 | 6.3e-6 |
| 60 | 1.2e-3 |
| 137 | 3.3e-4 |

## Size of the energy error

| Layers | Error, uniform divergence | Largest error, any divergence | Worst layer |
|---|---|---|---|
| 2 | -0.685 % | 20.157 % | 1 |
| 5 | -0.193 % | 2.966 % | 5 |
| 19 | -0.328 % | 0.478 % | 1 |
| 31 | -0.330 % | 0.593 % | 1 |
| 60 | -0.024 % | 0.145 % | 1 |
| 137 | -0.007 % | 0.046 % | 1 |

This is the remainder in `energy_conversion_error`, for 1013.25 hPa at the surface and temperatures close to the standard atmosphere. It is divided by the energy conversion for uniform divergence.

- **Uniform divergence:** the relative error when all layers have the same divergence. It is also the relative error of the stored-energy identity.
- **Any divergence:** the largest error among all divergence profiles that are nowhere larger in absolute value than in the uniform case. It is not relative to the conversion for that profile, which can be zero when the divergence changes sign. The last column names the layer that contributes most.

The levels for 19 and 31 layers are those in `sudefo_vv1.F90`. The others are synthetic and smooth; we did not have the operational 137-level table. So the last two rows show that the error becomes small on many smooth levels, not what it is in operations. Between the code's own 19 and 31 levels it does not shrink. These numbers are computed, not proved, and they concern one column, not a forecast.

# Convection of OpenIFS: recorded results

## `CUDTDQN` and `CUBIDIAG`

- **Fortran:** `cudtdqn.F90`, which calls `cubidiag.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Convection.lean](Convection.lean) evaluates the definitions of `Bjerknes/Physics/ConvectionColumn.lean` and `Bjerknes/Physics/ConvectionTendency.lean` with fractions, on exactly the numbers that the Fortran read. It computes the latent heat of the mixed phase itself.
- **Columns:** 40 made-up columns with 60 levels, time step 1800 s. The fluxes of the draughts are random numbers of realistic size. They do not come from a computation of draughts, and they do not fit together, so that a missing term or a wrong sign shows. What the draughts hand over is not zero above the convection either, where the routine must ignore it. Two columns have no convection, and ten have no downdraught. The cloud tops lie between levels 8 and 37.
- **Options:** the defaults, implicit solution without the rates of change of the model in it (`RMFSOLTQ = 1`, `RMFSOLRHS = 0`, `RMFADVW = 0`, `LMFENTHCONS` off).
- **Repeat it:** `convection/run.sh WORK_DIR`. CI does so when these files change.

The net mass flux is downward at 27 levels. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUDTDQN` | rate of change of temperature | 2280 | 8.31e-14 | 7.45e-12 | 1.20e-1 |
| `CUDTDQN` | `PENTH`, the part of convection | 2280 | 8.25e-14 | 7.44e-12 | 1.20e-1 |
| `CUDTDQN` | rate of change of humidity | 2280 | 4.05e-15 | 7.71e-14 | 1.28e-1 |

Errors and estimates are divided by the largest value in the column. The estimates follow the rounding errors through the layers and are chosen to be safe; they are not proved. The run fails if an error exceeds its estimate. Above the convection and in the columns without it, the rates of change must stay exactly as they were, and `PENTH` must be zero. Of the 2280 numbers in each row, 778 are above the convection; the other 1502 test the formulas.

**What it shows.** On these cases the two routines compute what the definitions in Lean say, up to rounding, also where the net mass flux is downward. To see whether the comparison would notice an error, we repeated the calculation of the Fortran in Python and put 24 errors into it, such as a wrong sign, a missing term, a downdraught left out, or a wrong first layer. The comparison rejected each of them.

**What it does not show.** The columns are not states of the atmosphere, and the routines that compute the draughts were not run. `CUBIDIAG` was run only through `CUDTDQN`. In the lowest layer `CUDTDQN` ignores what the draughts hand over; here it is zero there, as we read from the code that it always is. With these options the routine does not use the precipitation fluxes and the type of convection, and the saturation humidity cancels. The surrounding modules are stand-ins written for this project.

## `CUFLXN`

- **Fortran:** `cuflxn.F90` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Fluxes.lean](Fluxes.lean) evaluates the definitions of `Bjerknes/Physics/ConvectiveFluxes.lean` and `Bjerknes/Physics/ConvectivePrecipitation.lean` with fractions, rounded to 200 binary digits after the point from layer to layer. Saturation vapour pressure, liquid part and rate of evaporation contain exponential functions; their formulas are repeated, and nothing proves that this is done correctly. Which layers a formula applies to, and the area where it rains, are written in this file only.
- **Columns:** 40 made-up columns with 60 levels, time step 1800 s, all three types of convection, over land and sea. Two have no convection, and the downdraught is missing in ten, stronger than the updraught in some, and ends above the cloud base, just below it, or at the ground. In some columns it takes up more than falls. Some mid-level convection has a layer where a part of the snow melts above air colder than 0 °C.
- **Options:** the defaults (`LMFDSNOW`, `LMFWETB` and `LMFGLAC` on).

The downdraught is scaled in 17 columns and continued to the ground in 6. Snow melts in 54 layers of the first loop, and 41 have a liquid part between 0 and 1. In 558 layers of the two loops no precipitation is left. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUFLXN` | mass flux of the updraught | 2280 | 1.71e-16 | 4.44e-15 | 9.87e-2 |
| `CUFLXN` | dry static energy, updraught | 2280 | 2.31e-15 | 5.11e-14 | 8.52e-2 |
| `CUFLXN` | vapour, updraught | 2280 | 4.03e-16 | 2.12e-14 | 1.05e-1 |
| `CUFLXN` | cloud water, updraught | 2280 | 0 | 4.44e-15 | 0 |
| `CUFLXN` | mass flux of the downdraught | 2280 | 2.56e-16 | 4.44e-15 | 7.81e-2 |
| `CUFLXN` | dry static energy, downdraught | 2280 | 4.13e-14 | 9.87e-13 | 8.94e-2 |
| `CUFLXN` | vapour, downdraught | 2280 | 9.37e-16 | 3.57e-14 | 9.07e-2 |
| `CUFLXN` | detrainment of the downdraught | 2280 | 1.38e-16 | 2.43e-14 | 6.70e-2 |
| `CUFLXN` | rain | 2318 | 6.08e-14 | 1.02e-11 | 1.90e-1 |
| `CUFLXN` | snow | 2318 | 5.09e-14 | 2.26e-12 | 1.01e-1 |
| `CUFLXN` | rain handed over | 2280 | 2.87e-15 | 1.08e-12 | 7.29e-2 |
| `CUFLXN` | snow handed over | 2280 | 1.99e-15 | 1.60e-13 | 7.57e-2 |
| `CUFLXN` | melting | 2280 | 1.02e-13 | 2.07e-12 | 1.92e-1 |
| `CUFLXN` | freezing | 2280 | 1.65e-15 | 4.99e-14 | 7.62e-2 |
| `CUFLXN` | `PDMFUP` | 2280 | 1.46e-15 | 7.86e-11 | 5.61e-2 |
| `CUFLXN` | `PDMFDP` | 2280 | 9.36e-16 | 6.47e-12 | 7.55e-2 |
| `CUFLXN` | saturation humidity | 2280 | 2.20e-15 | 1.65e-13 | 2.99e-2 |
| `CUFLXN` | `PRAIN` | 38 | 4.03e-16 | 8.88e-15 | 4.54e-2 |

The estimates of this table are chosen in the same way. For the precipitation they may reach 1e-10 of the largest value, because most of it can evaporate and the rest then has a larger relative error. Of the numbers in a row, those above the convection are zero, except at the first level, which the routine leaves alone.

**What it shows.** On these cases the routine computes what the definitions say, up to rounding. We put 15 errors into the Lean program, such as another limit of the relative humidity, a wrong exponent for mid-level convection, or the pressure of the wrong level. The comparison rejected 14. The other one, nothing handed over in the layer below the cloud base level, changes nothing, because no precipitation forms there.

**What it does not show.** The draughts are random numbers, not the result of a computation, and the columns are not states of the atmosphere. In the program `0.6` in the area for deep convection is a single-precision number, also in a double-precision build; the comparison uses that number.

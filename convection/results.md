# Convection tendencies of OpenIFS: recorded result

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

**What it does not show.** The columns are not states of the atmosphere, and the routines that compute the draughts were not run. `CUBIDIAG` was run only through `CUDTDQN`. In the lowest layer `CUDTDQN` ignores what the draughts hand over; here it is zero there, as we read from the code that it always is. With these options the routine does not use the precipitation fluxes and the type of convection, and the saturation humidity cancels.  The surrounding modules are stand-ins written for this project.

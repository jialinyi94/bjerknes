# Semi-implicit solver of OpenIFS: recorded result

- **Fortran:** `spcimpfinit.F90`, `spcimpfsolve.F90` with `simplico.F90`, and `spcimpfpost.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Solver.lean](Solver.lean) evaluates the formulas behind `coupling`, `simplico`, `initVorticity` and `postVorticity` with complex numbers whose parts are rational, on exactly the numbers that the Fortran read. Only the square root in `epsilon` is approximated, to 60 decimal places.
- **Cases:** truncations 1, 2, 5 and 21 with every zonal wavenumber; eigenvalues 110000, 2300 and 0 m²/s²; time steps of 2700 s and 40000 s. The second is far too long for a forecast. It makes the Coriolis coupling strong.
- **Repeat it:** `solver/run.sh WORK_DIR`. CI does so when these files change.

8 files, all errors within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SPCIMPFINIT` | `PSPVOR` | 3348 | 2.73e-16 | 4.37e-15 | 1.23e-1 |
| `SPCIMPFINIT` | `PSPAUX` | 3348 | 1.02e-15 | 1.97e-14 | 1.23e-1 |
| `SPCIMPFSOLVE` | `PSPDIVP`, with `SIMPLICO` | 3348 | 8.46e-16 | 8.85e-14 | 5.39e-2 |
| `SPCIMPFPOST` | `PSPVOR` | 3348 | 4.46e-16 | 9.20e-15 | 2.83e-1 |

Real and imaginary parts count as separate numbers; 696 of the 13,392 are imaginary parts for `m = 0`, which are zero. Errors and estimates are divided by the largest value for the same zonal wavenumber and mode. The estimate adds the largest possible rounding error of every operation to first order; it is not proved. The run fails if an error exceeds it.

**What it shows.** On these cases the routines compute what the definitions in Lean say, up to rounding. `SPCIMPFSOLVE` builds the coefficients and calls `SIMPLICO`, so these two are tested together.

**What it does not show.** The eigenvalues are typed in, not computed by `SUSI`. The change to vertical modes in `SPCSI` is not run. For `m = 0` the imaginary parts and the global mean are set to zero in the input, as for a real field. The definitions leave out the global mean; the run only checks that its results are zero. The surrounding modules are stand-ins written for this project, and the two routines that move fields between tasks only copy. Truncations above 21 were not run.

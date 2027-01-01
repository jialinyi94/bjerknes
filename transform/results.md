# Spectral transform library of OpenIFS: recorded result

- **Fortran:** the library `ectrans` as contained in `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, with its support library `fiat`, unmodified, double precision, one task, without MPI, FFTW or MKL. [driver.F90](driver.F90) calls its public interface: `SETUP_TRANS`, `TRANS_INQ`, `INV_TRANS` and `DIR_TRANS`. Its choices in `SETUP_TRANS` are those that the model makes by default for these truncations: `SUPOL` for the Legendre functions, `FFT992` for the Fourier transform, and no fast Legendre transform.
- **Compiler:** GNU Fortran 13.3.0 with the library's own `Release` settings, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Transform.lean](Transform.lean) follows the formulas of `latitude`, `latitudeWeight`, `legendre`, `toGrid`, `toSpectral`, `toGridWind`, `toSpectralWind`, `eastWestDerivative`, `northSouthDerivative`, `zonalWind`, `meridionalWind`, `vorticity` and `divergence`, on exactly the numbers that the Fortran read. They contain square roots, cosines and zeros of polynomials, so it works with 200 binary digits after the point.
- **Cases:** full grids: truncation 5 on 8 rows of 16 points, 21 on 32 rows of 64 points, which is the grid of the dry step, and 31 on the same rows. The last has only one row more than the truncation, which is the least that the theorems allow. Inputs are pseudo-random: in spectral space up to the truncation for `INV_TRANS`, and on the grid for `DIR_TRANS`.
- **Repeat it:** `transform/run.sh WORK_DIR`. CI does so when these files change.

3 files, all errors within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SUGAW` | `PL` | 72 | 2.19e-16 | 4.62e-16 | 4.74e-1 |
| `SUGAW` | `PW` | 72 | 6.69e-15 | 5.11e-14 | 1.43e-1 |
| `SUPOL` | `PDDPOL` | 13468 | 1.17e-14 | 1.30e-12 | 4.87e-1 |
| `INV_TRANS` | scalar | 4224 | 8.35e-15 | 3.03e-12 | 3.32e-2 |
| `INV_TRANS` | north-south derivative | 4224 | 1.29e-14 | 7.18e-11 | 1.40e-2 |
| `INV_TRANS` | east-west derivative | 4224 | 8.91e-15 | 8.50e-12 | 1.77e-2 |
| `INV_TRANS` | `u` | 4224 | 6.40e-15 | 3.77e-11 | 9.38e-3 |
| `INV_TRANS` | `v` | 4224 | 4.44e-15 | 3.47e-11 | 1.57e-2 |
| `DIR_TRANS` | scalar | 1604 | 4.06e-15 | 2.44e-12 | 9.35e-3 |
| `DIR_TRANS` | vorticity | 1604 | 4.62e-15 | 1.60e-11 | 4.96e-3 |
| `DIR_TRANS` | divergence | 1604 | 5.61e-15 | 1.35e-11 | 6.79e-3 |

Errors and estimates are divided by the largest value of the quantity in the same case. The estimates follow how errors in the latitudes, the Legendre functions and the sums spread. They are rough and not proved. For the fields they add up hundreds of terms of any sign, so the real errors are far below them. The run fails if an error exceeds its estimate, or if an estimate exceeds 1e-11 of the largest value, for fields 1e-10.

**What it shows.** On these cases the library computes what the formulas in Lean say, up to rounding. `INV_TRANS` runs `LTINV`, which calls `PREPSNM`, `VDTUV`, `SPNSDE`, `LEINV` and `ASRE1B`, and then `FSC` and `FTINV`. `DIR_TRANS` runs `FTDIR`, and then `LTDIR`, which calls `PRFI2` with `PRFI2B`, `LDFOU2`, `LEDIR`, `PREPSNM` and `UVTVD`. These are tested together, not one by one. `SUPOL` uses the coefficients of `INI_POL`, and the wind and the derivatives those of `PRE_SULEG`.

**What it does not show.** That `Transform.lean` evaluates the definitions is not proved. It uses the recurrence in the degree for the Legendre functions, by which they are defined, not the one of Belousov, which is proved to give the same. Only the northern half of the Legendre functions is stored by the library and compared. The estimates for the fields are hundreds of times larger than the errors, so a deviation of about 1e-11 would not be noticed. Reduced grids, vorticity and divergence on the grid, which the model also asks for, the east-west derivatives of the wind, several tasks, single precision and truncations above 31 were not run.

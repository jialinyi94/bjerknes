# Comparison with OpenIFS: recorded result

- **Fortran:** `gphpre.F90` and `gpgeo.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision, `LVERTFE=.FALSE.`, `NDLNPR=0`.
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** rational bounds with 128-bit rounding and 42 series terms.
- **Repeat it:** `compare/run.sh WORK_DIR`. CI does so for every pull request.

64 cases, all within twice the rounding estimate.

| Quantity | Numbers | Largest error | Largest relative error | Error / estimate |
|---|---|---|---|---|
| `presh` | 10608 | 1.07e-11 | 1.53e-16 | 6.89e-1 |
| `delp` | 10416 | 2.07e-11 | 3.31e-14 | 6.65e-1 |
| `delta` | 10416 | 7.57e-16 | 7.16e-14 | 4.39e-1 |
| `alpha` | 10416 | 3.84e-14 | 1.84e-11 | 3.63e-1 |
| `rtgr` | 10416 | 3.12e-18 | 1.66e-13 | 5.22e-1 |
| `presf` | 10416 | 1.98e-9 | 3.83e-14 | 5.03e-1 |
| `phih` | 10608 | 3.38e-10 | 1.06e-14 | 2.84e-1 |
| `phif` | 10416 | 3.14e-9 | 1.94e-12 | 1.88e-1 |

Errors are in SI units: Pa for pressures, J/kg for geopotential (`phih`, `phif`), 1/Pa for `rtgr`.

**How to read it.** The error is the distance from a Fortran number to the far end of the proved bounds, so it is at least the true difference from the real-valued definition. The last column divides it by a rounding estimate made from the input before the comparison; the limit is 2.

**What it shows.** On these cases the Fortran code computes the formulas in `Bjerknes/Column/Defs.lean` up to rounding. It is a test, not a proof about the program. The level coefficients are synthetic.

**Least accurate quantity.** `alpha` loses up to five digits in thin layers, because it is the difference of two numbers close to 1. Its effect on geopotential is below 1e-8 J/kg.

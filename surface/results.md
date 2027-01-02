# Surface of OpenIFS: recorded results

## `SURFSEB_CTL`

- **Fortran:** `surfseb_ctl_mod.F90` and the modules with its settings, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, as on GitHub's `ubuntu-24.04` image.
- **Lean:** [Balance.lean](Balance.lean) repeats the formulas of `Bjerknes/Physics/SurfaceBalance.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. Which tiles sublimate, how much sunlight passes through the plants, and how much more the surface radiates per kelvin are written in `Balance.lean` only.
- **Cells:** 160 made-up grid cells with nine tiles, some of which cover nothing. Water, plants and snow are at temperatures between about 245 and 305 K, saturation rises with temperature by 6.5 % per kelvin, and the exchange coefficients go up to 0.1 kg/(m² s). The linear relations to the lowest layer are random too. In half of the cells the lake is frozen.
- **Options:** the defaults `LELWDD`, `LELWTL` and `RVTMP2 = 0`, and no tile for towns. The conductivities that the routine computes and then replaces by the given ones have other values, so that they would show. Only for open water and lakes both are 1e10.
- **Repeat it:** `surface/run.sh WORK_DIR`. CI does so when these files change.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SURFSEB_CTL` | static energy of the lowest layer | 160 | 4.12e-16 | 9.43e-15 | 4.35e-1 |
| `SURFSEB_CTL` | water of the lowest layer | 160 | 9.84e-15 | 3.88e-13 | 4.10e-1 |
| `SURFSEB_CTL` | static energy of the skin | 1440 | 1.39e-15 | 3.86e-14 | 2.32e-1 |
| `SURFSEB_CTL` | skin temperature | 1440 | 1.48e-15 | 3.90e-14 | 2.17e-1 |
| `SURFSEB_CTL` | flux of dry static energy | 1440 | 6.44e-14 | 1.82e-12 | 1.85e-1 |
| `SURFSEB_CTL` | flux of heat | 1440 | 6.44e-14 | 1.82e-12 | 1.85e-1 |
| `SURFSEB_CTL` | flux of water | 1440 | 2.73e-14 | 8.39e-13 | 1.29e-1 |
| `SURFSEB_CTL` | flux of latent heat | 1440 | 2.41e-14 | 8.39e-13 | 1.28e-1 |
| `SURFSEB_CTL` | net longwave radiation | 1440 | 2.71e-14 | 9.05e-13 | 8.41e-2 |
| `SURFSEB_CTL` | heat conducted down | 1120 | 3.10e-14 | 1.30e-12 | 1.85e-1 |
| `SURFSEB_CTL` | the same over open water and lakes | 320 | 2.30e-5 | 2.18e-4 | 2.17e-1 |

Errors and estimates are divided by the largest value in the cell, among the tiles of the row. Open water and lakes, also frozen ones, have a conductivity of 1e10 W/(m² K), which keeps the skin at the temperature below it. The heat conducted down is there this number times a tiny difference of temperatures, so rounding leaves only four or five digits of it. The program uses it for output only.

The last determinant, by which the program divides, is at least 1.007 in all cells. The condition under which the library proves that it is at least 1 holds in 158 of the 160 cells.

We put 38 deliberate errors into the program for the comparison, such as a missing term, a wrong tile or a wrong sign. It rejects each of them.

**What it does not show.** The cells are not states of a model. The routine was called alone, not by `VDFDIFH`. That the two fit together is proved (`new_eq_mixing`), not tested.

# Turbulence of OpenIFS: recorded results

## `VDFDIFM` and `VDFINCR`

- **Fortran:** `vdfdifm.F90` and `vdfincr.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, as on GitHub's `ubuntu-24.04` image.
- **Lean:** [Turbulence.lean](Turbulence.lean) repeats the formulas of `Bjerknes/Physics/WindDiffusion.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. The fluxes at all levels, the rates of water and static energy, which `VDFINCR` only adds up, and the sums of the two parts of the heat over the column are written in `Turbulence.lean` only.
- **Columns:** 160 made-up columns with 60 levels, in four runs with time steps of 900 and 3600 s. The wind is random in every layer, up to 40 m/s in the first component and 20 m/s in the second. Within each run the mixing ranges over five orders of magnitude. Half of the columns have a current at the ground. The others have small hills in the lowest 15 layers and mountains, with implicit drag in the lowest 10 layers and an explicit part above. In the last run mixing is weak, and the other processes take away 70 to 95 % of the wind in each layer.
- **Options:** the defaults, a solution for 1.5 times the step (`RVDIFTS`), which the driver passes as `VDFMAIN` does. The routine gets a mass flux and must ignore it.
- **Repeat it:** `turbulence/run.sh WORK_DIR`. CI does so when these files change.

In 40 columns mixing and the small hills take heat from the column, at most 1.04e1 W/m². These are the columns of the last run, where mixing makes the wind stronger.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VDFDIFM` | wind for the longer step, `U` | 9600 | 1.94e-13 | 5.02e-12 | 1.88e-1 |
| `VDFDIFM` | rate from small hills, `U` | 9600 | 1.55e-14 | 9.15e-13 | 1.89e-1 |
| `VDFDIFM` | rate from mountains, `U` | 9600 | 1.47e-14 | 8.58e-13 | 1.76e-1 |
| `VDFDIFM` | rate from mixing and small hills, `U` | 9600 | 1.20e-13 | 3.09e-12 | 1.86e-1 |
| `VDFINCR` | rate of change, `U` | 9600 | 1.23e-13 | 3.03e-12 | 1.86e-1 |
| `VDFINCR` | stress from mixing and small hills, `U` | 9760 | 1.31e-13 | 1.32e-11 | 8.30e-2 |
| `VDFINCR` | stress from mountains, `U` | 9760 | 1.13e-14 | 9.65e-13 | 1.78e-1 |
| `VDFINCR` | stress from small hills, `U` | 9760 | 1.06e-14 | 1.07e-12 | 1.00e-1 |
| `VDFINCR` | stress from small hills at the ground, `U` | 160 | 1.85e-13 | 2.47e-11 | 3.08e-2 |
| `VDFDIFM` | wind for the longer step, `V` | 9600 | 1.57e-13 | 5.56e-12 | 2.10e-1 |
| `VDFDIFM` | rate from small hills, `V` | 9600 | 3.36e-14 | 1.30e-12 | 1.81e-1 |
| `VDFDIFM` | rate from mountains, `V` | 9600 | 1.15e-14 | 8.68e-13 | 1.72e-1 |
| `VDFDIFM` | rate from mixing and small hills, `V` | 9600 | 1.40e-13 | 4.92e-12 | 1.95e-1 |
| `VDFINCR` | rate of change, `V` | 9600 | 1.26e-13 | 4.72e-12 | 1.91e-1 |
| `VDFINCR` | stress from mixing and small hills, `V` | 9760 | 1.42e-13 | 1.49e-11 | 8.76e-2 |
| `VDFINCR` | stress from mountains, `V` | 9760 | 1.69e-14 | 1.89e-12 | 1.72e-1 |
| `VDFINCR` | stress from small hills, `V` | 9760 | 2.41e-14 | 9.61e-13 | 6.99e-2 |
| `VDFINCR` | stress from small hills at the ground, `V` | 160 | 5.07e-14 | 9.14e-12 | 2.76e-2 |
| `VDFINCR` | energy that mountains take | 9600 | 3.15e-14 | 1.04e-10 | 3.05e-2 |
| `VDFINCR` | rate of static energy without heat | 9600 | 7.87e-17 | 2.22e-16 | 4.99e-1 |
| `VDFINCR` | rate of static energy | 9600 | 4.44e-14 | 4.91e-12 | 3.53e-1 |
| `VDFINCR` | rate of water | 9600 | 9.60e-17 | 2.22e-16 | 5.00e-1 |
| `VDFINCR` | heat in the column from mixing | 160 | 1.44e-14 | 1.33e-12 | 2.20e-2 |
| `VDFINCR` | heat in the column from mountains | 160 | 1.16e-13 | 7.89e-10 | 1.78e-3 |

Errors and estimates are divided by the largest value in the column. The estimates follow the rounding errors through the formulas; they are not proved. The run fails if an error exceeds its estimate. `VDFINCR` forms the energies as differences of almost equal squares, so their estimates are larger.

We put 37 deliberate errors into the program for the comparison, such as a wrong step, a missing term or a wrong sign. It rejects each of them.

**What it does not show.** The columns are not states of the atmosphere, and how strong mixing and drag are is random here; the routines that compute them were not run. So whether mixing ever cools a column in the model is not known. Each column of the last run has a current at the ground or an explicit part of the drag, so none of them shows the case without both; the example in `BjerknesTest/WindDiffusion.lean` does. The scheme with two solutions per step (`LWDS`) was not run, and the level where mixing starts was always the highest one, as in `VDFMAIN`.

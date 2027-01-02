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

**What it does not show.** The columns are not states of the atmosphere, and how strong mixing and drag are is random here; the routines that compute them were not run together with it. So whether mixing ever cools a column in the model is not known. Each column of the last run has a current at the ground or an explicit part of the drag, so none of them shows the case without both; the example in `BjerknesTest/WindDiffusion.lean` does. The scheme with two solutions per step (`LWDS`) was not run, and the level where mixing starts was always the highest one, as in `VDFMAIN`.

## `VDFTOFDC` and `VDFDPBL`

- **Fortran:** `vdftofdc.F90` and `vdfdpbl.F90` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Profiles.lean](Profiles.lean) repeats the formulas of `Bjerknes/Physics/SmallHills.lean` and `Bjerknes/Physics/BoundaryLayerHeight.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. `VDFTOFDC` writes its constants in single precision, and the program for the comparison uses these values.
- **Columns:** 160 made-up columns with 60 levels. The wind is random, and in one of ten of the lowest layers there is almost none. The air is unstable up to a random height and stable above. In one of four columns it is unstable everywhere. In one of ten it is very stable and almost calm in the ten lowest layers. The standard deviation of the height of the hills is up to 100 m, and four columns have none.
- **Options:** the defaults, `RTOFDALPHA = 24`.

In 40 columns no layer is above 1/4. In 16 columns the first layer above the lowest one is. In 145 of the layers that the search visits the wind counts as 0.1 m/s.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VDFTOFDC` | drag of small hills | 9600 | 3.76e-16 | 6.78e-15 | 1.27e-1 |
| `VDFDPBL` | height of the boundary layer | 160 | 6.45e-13 | 1.29e-10 | 5.14e-3 |

Errors and estimates are divided by the largest value in the column. The Richardson number contains a difference of almost equal static energies, so the estimate for the height is larger.

We put 26 deliberate errors into the program for the comparison. It rejects 25 of them, also the decimal constants in place of those in single precision. It does not notice when the `1e-10` that `VDFDPBL` adds to the static energy of the lowest layer is missing, because this is less than the estimate of the rounding error.

**What it does not show.** The columns are not states of the atmosphere. `VDFDPBL` also gets the fluxes at the ground and the least friction velocity of the surface scheme. It does not use them, and here they are zero and a fixed number. No layer is exactly at 5000 m or at 1/4, so what the program does there is not tested. A planet of another size (`RPLRG`) was not run.

## `VDFEXCU`

- **Fortran:** `vdfexcu.F90` with `fcvdfs.func.h` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Strength.lean](Strength.lean) repeats the formulas of `Bjerknes/Physics/MixingStrength.lean`, and the search of `Bjerknes/Physics/BoundaryLayerHeight.lean`, with 200 binary digits after the point. Nothing proves that it repeats them correctly.
- **Columns:** 160 made-up columns with 60 levels. At the ground one of four is stable, one has a dry mixed layer, one stratocumulus and one cumulus. The Richardson numbers, the levels of the top and of the cloud and the heating by radiation are random and do not fit the temperature and the wind, so that a wrong index shows. In one of ten columns the negative Richardson numbers are a thousand times larger, far beyond real values, so that the upper limit acts. Some columns are made for one branch: wind so strong that the search for the height of the boundary layer finds nothing, almost no wind near the ground, and fluxes and jumps close to the thresholds.
- **Options:** the defaults, without random perturbations (`LSPP`) and without less mixing in the stratosphere (`LRDIFF_STRATO`), for a planet of the size of the Earth (`RPLRG` and `RPLDARE` are 1).

Of the 9440 levels 5451 have stable air and 3989 unstable or neutral air. 1593 are in a mixed layer, 501 of them with cooling at the top of a cloud and 134 with the formula for a mixed layer with a cloud base, and 81 are at the top of a mixed layer and have mixing there. At 16 tops the jump is between 0 and 0.002 K, around the threshold. The upper limit acts at 72 levels, at 976 the wind differs so little that the least value counts, and at 130 the mixing length for stable air is at its limit of 300 m. The search for the height of the boundary layer runs in 37 columns and finds it in 25.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VDFEXCU` | diffusivity for heat | 9440 | 3.91e-14 | 3.29e-11 | 1.38e-1 |
| `VDFEXCU` | diffusivity for the wind | 9440 | 6.82e-14 | 5.74e-11 | 1.45e-1 |
| `VDFEXCU` | coefficient for heat, `PCFH` | 9440 | 4.85e-14 | 4.07e-11 | 1.81e-1 |
| `VDFEXCU` | coefficient for the wind, `PCFM` | 9440 | 6.84e-14 | 5.74e-11 | 1.37e-1 |

Errors and estimates are divided by the largest value in the column. The run fails if an estimate is above 1e-10.

We put 77 deliberate errors into the program for the comparison. It rejects 71 of them. One of the other six is the missing `1e-10` in the search for the height, which is less than the estimate of the rounding error. The other five do not change the result for these columns. At the top of the mixed layer the last formula replaces the one before. The test that the top is not at the lowest levels follows from the level. Where there is a mixed layer the flux of buoyancy always goes up, so a test of its sign and a lower limit are idle. And 10 m in place of 0 for a height that is not found gives the same mixing length.

**What it does not show.** The columns are not states of the atmosphere. `VDFHGHTN`, which finds the top of the mixed layer, and the scheme for the ground were not run. The lowest level, which belongs to the scheme for the ground, is not compared. The upper limit never acts in a mixed layer, and the least values that keep the program from dividing by zero (`ZEPSILON`) never act.

## `VDFDIFH`

- **Fortran:** `vdfdifh.F90` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Heat.lean](Heat.lean) repeats the formulas of `Bjerknes/Physics/HeatDiffusion.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. What the program adds to the fluxes for the snow, and the rate of the skin temperature, are written in `Heat.lean` only.
- **Columns:** 160 made-up columns with 60 levels and nine kinds of surface, for steps of 900 s and 3600 s. In 78 of them updraughts carry mass, in 20 up to the highest layer and in the others through at most 30 layers, and at most as much as the limit in `VDFHGHTN` allows. The strength of mixing is random between 0.0001 and 10 kg/(m² s).
- **Ground:** a stand-in takes the place of the surface scheme `SURFSEB`. It computes the fluxes from the value that the lowest layer would have without them, and then the value of this layer with the linear relation that `VDFDIFH` gives to it.
- **Options:** the defaults, so no snow in several layers (`LESNML`) and no given fluxes at the ground (`LDFLUX1D`).

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VDFDIFH` | static energy for the longer step | 9600 | 3.94e-13 | 9.08e-11 | 2.01e-1 |
| `VDFDIFH` | rate of static energy | 9600 | 6.91e-12 | 4.13e-10 | 2.01e-1 |
| `VDFDIFH` | flux of heat into the ground | 1440 | 9.63e-13 | 2.00e-10 | 1.82e-1 |
| `VDFDIFH` | rate of the skin temperature | 1440 | 9.57e-13 | 2.00e-10 | 3.81e-1 |
| `VDFDIFH` | water for the longer step | 9600 | 2.77e-14 | 4.18e-12 | 1.99e-1 |
| `VDFDIFH` | rate of water | 9600 | 8.08e-14 | 4.04e-12 | 1.98e-1 |
| `VDFDIFH` | flux of water into the ground | 1440 | 4.95e-14 | 2.88e-12 | 2.61e-1 |
| `VDFDIFH` | the same without stress of the plants | 1440 | 8.30e-14 | 4.75e-12 | 2.45e-1 |
| `VDFDIFH` | flux of latent heat | 1440 | 4.95e-14 | 2.88e-12 | 2.02e-1 |

Errors and estimates are divided by the largest value in the column. The rate of static energy is a small difference of large numbers, so its estimate is larger.

The water for the longer step is negative somewhere in 7 columns, and the water after the step in 6. In two of the 7 the made-up flux into the ground takes more water than the lowest layer has; one of these has no updraughts. In the other five the updraughts are the reason. In all these columns neighbouring layers differ much more than in the atmosphere, so this does not say that it happens in the model.

We put 36 deliberate errors into the program for the comparison, such as a missing term, a wrong index or a wrong sign. It rejects each of them.

**What it does not show.** The columns are not states of the atmosphere. The surface scheme was not run, so its energy balance and its skin temperature are not tested, and neither are fluxes that depend on the new value of the lowest layer. `RVTMP2` is zero by default, so the heat that the vapour from snow carries is zero here too.

## `VDFHGHTN`

- **Fortran:** `vdfhghtn.F90` from the same commit, with `satur.F90`, `cuinin.F90`, `cubasen.F90` and `cuadjtq.F90`, which it calls, all unmodified, double precision, same compiler.
- **Lean:** [Updraught.lean](Updraught.lean) repeats the formulas of `Bjerknes/Physics/MixedLayerUpdraught.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. The Richardson number, the rules for the four kinds of boundary layer, the heights and the static energy of the updraughts are written in `Updraught.lean` only.
- **The parcel:** the driver calls the routines that let it rise before, in the same way, and writes down what they give. The comparison starts from there. `CUBASEN` has its own comparison in [convection/results.md](../convection/results.md).
- **Columns:** 160 made-up columns with 60 levels, for steps of 900 s and 3600 s, each with a well mixed layer and, in all but 20, a jump of temperature and stable air above it. In the 20 the air above is neutral, so that a parcel can rise above 500 hPa. 17 are stable at the ground, 73 have no cloud, 15 stratocumulus and 55 cumulus. All 73 columns without cloud have updraughts. In 68 of them the limit on the mass flux acts, in 48 already at the lowest level. In 23 columns the top is higher than the 500 hPa that the program allows. In the last run a cloud may be only 50 hPa thick to count as stratocumulus, in place of 200 hPa, so that the thickness decides in one column.
- **Options:** the defaults, so the strength of the inversion comes from the static energy (`LLEIS`).

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `VDFHGHTN` | flux of buoyancy from the ground | 160 | 3.89e-15 | 1.24e-14 | 4.20e-1 |
| `VDFHGHTN` | Richardson number | 9600 | 5.67e-16 | 3.69e-15 | 2.12e-1 |
| `VDFHGHTN` | strength of the inversion | 160 | 1.55e-16 | 6.66e-16 | 2.33e-1 |
| `VDFHGHTN` | static energy of the updraughts | 9760 | 1.20e-16 | 5.13e-16 | 4.17e-1 |
| `VDFHGHTN` | water of the updraughts | 9760 | 1.06e-16 | 2.22e-16 | 4.98e-1 |
| `VDFHGHTN` | kind of boundary layer | 160 | 0 | 0 | 0 |
| `VDFHGHTN` | level of the top | 160 | 0 | 0 | 0 |
| `VDFHGHTN` | height of the top | 160 | 1.01e-16 | 4.44e-16 | 2.27e-1 |
| `VDFHGHTN` | height of the cloud base | 160 | 9.73e-17 | 4.44e-16 | 2.19e-1 |
| `VDFHGHTN` | level of the cloud base | 160 | 0 | 0 | 0 |
| `VDFHGHTN` | level of the cloud top | 160 | 0 | 0 | 0 |
| `VDFHGHTN` | mass flux | 9760 | 1.02e-15 | 1.15e-14 | 1.89e-1 |
| `VDFHGHTN` | wind in the updraughts, `U` | 9760 | 3.41e-16 | 8.76e-14 | 2.87e-2 |
| `VDFHGHTN` | wind in the updraughts, `V` | 9760 | 3.94e-16 | 8.17e-14 | 3.22e-2 |

We put 43 deliberate errors into the program for the comparison. It rejects 42. The other one lets the search for the top begin one level higher, where no parcel rises, so it changes nothing.

### Do the updraughts make water negative?

`HeatDiffusion.lean` leaves this open. The driver makes 10000 more columns with dry air near the ground, takes the updraughts from `VDFHGHTN` and the strength of mixing from `VDFEXCU`, and gives both to `VDFDIFH`, for steps between 450 s and 3600 s. No other process changes the water. The flux of water from the ground is given, while in the model it changes with the new value of the lowest layer. In about 30 % of the columns it is zero. 9120 of the columns have updraughts, and in 7999 of these the limit acts.

| | Columns | Negative at the end of the longer step | Negative after the step | Least part of its water that a layer keeps over the longer step |
|---|---|---|---|---|
| With the mixing of `VDFEXCU` | 9120 | 0 | 0 | 0.088 |
| Without mixing | 9120 | 800 | 398 | -5.6 |

The longer step is the one that the program solves for. Without mixing 800 columns get negative water, 799 of them in the lowest layer and 772 over ground that gives no water. How many columns this happens in depends mostly on how many of them have such ground. In these columns the mixing prevents it. This is a test on made-up columns, not a proof, and it does not include what the other processes do.

The condition under which the library proves that the water is not negative (`nonneg_new`) holds in only 88 of the 9120 columns. It is sufficient, not necessary: it leaves out the water that the sinking air and the mixing bring.

**What it does not show.** The columns are not states of the atmosphere. In no column has the cloud only one level, so the rule for this case is not tested. That the parcel is right is not tested here.

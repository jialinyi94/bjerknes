# Convection of OpenIFS: recorded results

## `CUDTDQN` and `CUDUDV` with `CUBIDIAG`

- **Fortran:** `cudtdqn.F90` and `cududv.F90`, which call `cubidiag.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Convection.lean](Convection.lean) evaluates the definitions of `Bjerknes/Physics/ConvectionColumn.lean`, `Bjerknes/Physics/ConvectionTendency.lean` and `Bjerknes/Physics/ConvectiveMomentum.lean` with fractions, on exactly the numbers that the Fortran read. It computes the latent heat of the mixed phase itself.
- **Columns:** 40 made-up columns with 60 levels, time step 1800 s. The fluxes of the draughts are random numbers of realistic size. They do not come from a computation of draughts, and they do not fit together, so that a missing term or a wrong sign shows. What the draughts hand over is not zero above the convection either, where the routine must ignore it. Two columns have no convection, and ten have no downdraught. The cloud tops lie between levels 8 and 37. The wind is random too, in every layer and in the draughts; it uses the same mass fluxes. `CUDUDV` also reads a second pair of mass fluxes (`PMFUO`, `PMFDO`), which it does not use with these options; they have other values here.
- **Options:** the defaults, implicit solution without the rates of change of the model in it (`RMFSOLTQ = 1`, `RMFSOLUV = 1`, `RMFSOLRHS = 0`, `RMFADVW = 0`, `LMFENTHCONS` and the stochastic perturbations off).
- **Repeat it:** `convection/run.sh WORK_DIR`. CI does so when these files change.

The net mass flux is downward at 27 levels. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUDTDQN` | rate of change of temperature | 2280 | 8.31e-14 | 7.45e-12 | 1.20e-1 |
| `CUDTDQN` | `PENTH`, the part of convection | 2280 | 8.25e-14 | 7.44e-12 | 1.20e-1 |
| `CUDTDQN` | rate of change of humidity | 2280 | 4.05e-15 | 7.71e-14 | 1.28e-1 |
| `CUDUDV` | rate of change of the wind, `PTENU` | 2280 | 6.32e-16 | 1.11e-14 | 1.34e-1 |
| `CUDUDV` | rate of change of the wind, `PTENV` | 2280 | 6.31e-16 | 1.13e-14 | 1.37e-1 |

Errors and estimates are divided by the largest value in the column. The estimates follow the rounding errors through the layers and are chosen to be safe; they are not proved. The run fails if an error exceeds its estimate. Above the convection and in the columns without it, the rates of change must stay exactly as they were, and `PENTH` must be zero. Of the 2280 numbers in each row, 778 are above the convection; the other 1502 test the formulas.

**What it shows.** On these cases the three routines compute what the definitions in Lean say, up to rounding, also where the net mass flux is downward. To see whether the comparison would notice an error, we repeated the calculation of `CUDTDQN` in Python and put 24 errors into it, such as a wrong sign, a missing term, a downdraught left out, or a wrong first layer. The comparison rejected each of them. For `CUDUDV` we put 4 errors into the Lean program, for instance the wind of the layer below, and one into a copy of the Fortran, the second pair of mass fluxes instead of the first. It rejected them too.

**What it does not show.** The columns are not states of the atmosphere, and the routines that compute the draughts were not run. `CUBIDIAG` was run only through the other two. In the lowest layer `CUDTDQN` ignores what the draughts hand over; here it is zero there, as we read from the code that it always is. With these options the routine does not use the precipitation fluxes and the type of convection, and the saturation humidity cancels. The heat from friction, which `CUMASTRN` adds after `CUDUDV`, is compared further below. The surrounding modules are stand-ins written for this project.

## `CUFLXN`

- **Fortran:** `cuflxn.F90` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Fluxes.lean](Fluxes.lean) evaluates the definitions of `Bjerknes/Physics/ConvectiveFluxes.lean` and `Bjerknes/Physics/ConvectivePrecipitation.lean` with fractions, rounded to 200 binary digits after the point from layer to layer. Saturation vapour pressure, liquid part and rate of evaporation contain exponential functions; their formulas are repeated, and nothing proves that this is done correctly. Some parts are written in this file only: which layers a formula applies to, the detrainment rate of the downdraught, the humidity at saturation where snow melts, and the changes of `PDMFUP`, `PDMFDP` and `PDPMEL` where nothing is left.
- **Columns:** 40 made-up columns with 60 levels, time step 1800 s, all three types of convection, over land and sea. Two have no convection, and the downdraught is missing in ten, stronger than the updraught in some, and ends above the cloud base, just below it, or at the ground. In some columns it takes up more than falls, in one it has a gap, and in one it would begin above the cloud, so that the routine takes it out. Some mid-level convection has a layer where snow melts above air colder than 0 °C. In two columns hardly anything falls.
- **Options:** the defaults (`LMFDSNOW`, `LMFWETB` and `LMFGLAC` on).

The downdraught is scaled in 17 columns and continued to the ground in 6. Snow melts in 56 layers of the first loop, and 68 have a liquid part between 0 and 1. In 691 layers of the two loops no precipitation is left. The program takes the melting back 3 times in the first loop, 5 times because next to nothing falls, and once because evaporation leaves nothing. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUFLXN` | mass flux of the updraught | 2280 | 1.31e-16 | 4.44e-15 | 1.11e-1 |
| `CUFLXN` | dry static energy, updraught | 2280 | 3.90e-15 | 8.02e-14 | 9.40e-2 |
| `CUFLXN` | vapour, updraught | 2280 | 3.06e-16 | 1.35e-14 | 4.03e-2 |
| `CUFLXN` | cloud water, updraught | 2280 | 0 | 4.44e-15 | 0 |
| `CUFLXN` | mass flux of the downdraught | 2280 | 3.22e-16 | 4.44e-15 | 8.67e-2 |
| `CUFLXN` | dry static energy, downdraught | 2280 | 3.09e-14 | 8.85e-13 | 8.64e-2 |
| `CUFLXN` | vapour, downdraught | 2280 | 4.23e-16 | 2.40e-14 | 8.71e-2 |
| `CUFLXN` | detrainment of the downdraught | 2280 | 2.29e-16 | 1.63e-14 | 6.93e-2 |
| `CUFLXN` | rain | 2318 | 8.51e-14 | 4.90e-12 | 1.97e-1 |
| `CUFLXN` | snow | 2318 | 3.50e-14 | 3.16e-12 | 1.01e-1 |
| `CUFLXN` | rain handed over | 2280 | 2.69e-15 | 3.32e-13 | 5.93e-2 |
| `CUFLXN` | snow handed over | 2280 | 5.15e-15 | 3.39e-13 | 6.00e-2 |
| `CUFLXN` | melting | 2280 | 1.04e-13 | 3.01e-12 | 2.03e-1 |
| `CUFLXN` | freezing | 2280 | 2.21e-15 | 9.99e-14 | 7.62e-2 |
| `CUFLXN` | `PDMFUP` | 2280 | 1.22e-15 | 1.09e-11 | 1.34e-2 |
| `CUFLXN` | `PDMFDP` | 2280 | 9.36e-16 | 6.47e-12 | 8.31e-2 |
| `CUFLXN` | saturation humidity | 2280 | 1.80e-15 | 1.59e-13 | 6.24e-2 |
| `CUFLXN` | `PRAIN` | 38 | 2.84e-16 | 8.88e-15 | 3.20e-2 |

The estimates of this table are chosen in the same way. For the precipitation they may reach 1e-10 of the largest value, because most of it can evaporate and the rest then has a larger relative error. Above the convection, the numbers are zero except at the first level, which the routine leaves alone; only the detrainment of the downdraught and the saturation humidity keep their values there. `KTYPE`, `LDDRAF`, `KTOPM2` and what the routine returns without convection are checked for equality, and so are `PLUDE` and `PLUDELI`.

**What it shows.** On these cases the routine computes what the definitions say, up to rounding. We put 23 errors into the Lean program, such as another limit of the relative humidity, a wrong exponent for mid-level convection, or the pressure of the wrong level. The comparison rejected 21. One of the others, nothing handed over in the layer below the cloud base level, changes nothing, because no precipitation forms there. The last one, a scaling without the tolerance of 1e-15, is not tested by these columns.

**What it does not show.** The draughts are random numbers, not the result of a computation, and the columns are not states of the atmosphere. In the program `0.6` in the area for deep convection is a single-precision number, also in a double-precision build; the comparison uses that number.

## `CUADJTQ`

- **Fortran:** `cuadjtq.F90` from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Adjust.lean](Adjust.lean) repeats the formulas of `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point, because they contain the exponential function. Nothing proves that it repeats them correctly.
- **Points:** for each of the seven values of `KCALL`, 400 made-up points between 190 K and 320 K and between 20 hPa and 1050 hPa, with a relative humidity over liquid up to 1.6. By default the convection scheme uses the values 1, 2, 3 and 6. The flag that leaves a point out is set for every seventh one; for `KCALL = 6` about half of the points count as shallow convection.

796 of 2800 points must stay as they are. Of the others, 416 start with a mix of liquid and ice and 785 with ice only. At 134 the cap on the vapour pressure acts. At 989 the second step goes back.

Where all is liquid and the cap does not act, no supersaturation is left. With a mix of liquid and ice before, between or after the steps, some is left at 321 of 487 points. The humidity is up to 1.50e-1 % above saturation.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUADJTQ` | temperature, `KCALL = 0` | 400 | 1.75e-16 | 8.89e-15 | 2.75e-1 |
| `CUADJTQ` | humidity, `KCALL = 0` | 400 | 9.25e-17 | 1.40e-15 | 1.73e-1 |
| `CUADJTQ` | temperature, `KCALL = 1` | 400 | 1.73e-16 | 4.47e-15 | 2.99e-1 |
| `CUADJTQ` | humidity, `KCALL = 1` | 400 | 6.60e-17 | 7.37e-16 | 1.46e-1 |
| `CUADJTQ` | temperature, `KCALL = 2` | 400 | 1.86e-16 | 8.20e-15 | 2.70e-1 |
| `CUADJTQ` | humidity, `KCALL = 2` | 400 | 1.03e-16 | 1.27e-15 | 1.93e-1 |
| `CUADJTQ` | temperature, `KCALL = 3` | 400 | 2.01e-16 | 8.24e-15 | 2.92e-1 |
| `CUADJTQ` | humidity, `KCALL = 3` | 400 | 9.62e-17 | 1.32e-15 | 1.84e-1 |
| `CUADJTQ` | temperature, `KCALL = 4` | 400 | 1.65e-16 | 6.68e-15 | 2.87e-1 |
| `CUADJTQ` | humidity, `KCALL = 4` | 400 | 1.26e-16 | 1.04e-15 | 2.43e-1 |
| `CUADJTQ` | temperature, `KCALL = 5` | 400 | 1.84e-16 | 6.88e-15 | 2.63e-1 |
| `CUADJTQ` | humidity, `KCALL = 5` | 400 | 6.95e-17 | 1.11e-15 | 1.43e-1 |
| `CUADJTQ` | temperature, `KCALL = 6` | 400 | 1.66e-16 | 4.11e-15 | 2.79e-1 |
| `CUADJTQ` | humidity, `KCALL = 6` | 400 | 9.43e-17 | 6.71e-16 | 1.77e-1 |

Errors and estimates are divided by the largest value of the 400 points. The points that must stay as they are did so exactly, and so did the levels above and below, which have other values. The supersaturation is that of the exact results, not of the Fortran.

**What it shows.** On these points the routine computes what the formulas say, up to rounding, in each of the three cases: liquid, ice, and a mix. We put 11 errors into the Lean program, such as the temperature range of the cloud scheme for the mix, a single step, or no limit to condensation. The comparison rejected each of them. It also rejected a copy of the Fortran that reads the level above and the one below in the first step.

**What it does not show.** The points are not states of a draught, so how often supersaturation is left in the model is not known. The formulas with `LPHYLIN` were not run.

## `CUININ` with `CUADJTQ`

- **Fortran:** `cuinin.F90`, which calls `cuadjtq.F90`, from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Halves.lean](Halves.lean) repeats the formulas of `Bjerknes/Physics/HalfLevels.lean` and `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. Some parts are written in this file only: where the adjustment is used, the values where it is not, the lowest boundary and the top of the model, and what the draughts begin with.
- **Columns:** 40 made-up columns with 60 levels and random noise, from very dry to 20 % above saturation. In half of them the humidity at saturation is computed as in the model, with a mix of liquid and ice. In the others it is that over liquid also below 0 °C; there much vapour freezes out at the boundary, and this tests the step that sets a negative humidity to zero. In the model the highest level of the adjustment (`NJKT2`) follows from the pressures of the levels; here it is set to 12.

The adjustment is used at 1880 boundaries. At 246 of them the layer above is supersaturated, and at 172 the humidity would be negative, 0 of them in the columns with the saturation of the model. At 1897 of 2320 boundaries the layer above has the larger dry static energy.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUININ` | temperature | 2400 | 3.76e-16 | 1.03e-14 | 4.22e-1 |
| `CUININ` | humidity | 2400 | 2.89e-14 | 1.03e-12 | 6.14e-2 |
| `CUININ` | humidity at saturation | 2400 | 1.20e-15 | 4.05e-14 | 6.17e-2 |
| `CUININ` | temperature, updraught | 2400 | 3.76e-16 | 1.03e-14 | 4.22e-1 |
| `CUININ` | humidity, updraught | 2400 | 2.89e-14 | 1.03e-12 | 6.14e-2 |
| `CUININ` | temperature, downdraught | 2400 | 3.76e-16 | 1.03e-14 | 4.22e-1 |
| `CUININ` | humidity, downdraught | 2400 | 2.89e-14 | 1.03e-12 | 6.14e-2 |

Errors and estimates are divided by the largest value in the column. The draughts begin with the same temperature and humidity, so their four rows repeat the first two. They must also begin with the wind of the layer above, without cloud water and with the label 0; the program checks that these numbers are exactly equal. Of the 2400 values of the humidity at saturation, the 40 at the top of the model are not set by the routine and test nothing.

**What it shows.** On these columns the routine computes what the formulas say, up to rounding, also at the lowest boundaries and where the adjustment begins. We put 15 errors into the Lean program, such as a single step of the adjustment, the supersaturation of the layer above kept, or the wind of the layer below. The comparison rejected each of them.

**What it does not show.** The columns are not states of the atmosphere. That no humidity becomes negative in the columns with the saturation of the model does not say that it never does. The formulas with `LPHYLIN` were not run.

## `CUBASEN` with `CUADJTQ`

- **Fortran:** `cubasen.F90`, which calls `cuadjtq.F90`, from the same commit, unmodified, double precision, same compiler. `cuinin.F90` prepares the values between the layers.
- **Lean:** [Base.lean](Base.lean) repeats the formulas of `Bjerknes/Physics/TestParcel.lean` and `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. Some parts are written in this file only: how one parcel rises from level to level, its speed at the start, the limits of the excess at the second level, the mean over up to three levels for parcels that start in the lowest 60 hPa, the freezing of new cloud water, the choice of the cloud base level, and what the routine keeps of each parcel.
- **Columns:** 40 made-up columns with 60 levels, each used in two ways: as the convection scheme does, where parcels from all levels up to level 27 are tried, and as the boundary layer scheme does, with the parcel from the ground alone and stronger mixing inside the cloud. In most columns the layers near the ground are thin. In some the air near the ground is cold and dry, in some a warm layer stops the clouds, in some the ground cools the air or makes it much warmer, and in two only the parcel from the highest level makes a cloud.
- **From start to end:** each parcel is followed with the numbers of the Lean program alone. In the condensation the effects of one error partly cancel, so they are estimated from small changes of temperature and humidity.

546 parcels rise, and 146 of them make a cloud that ends below the highest level. The cloud base is the lower level 198 times and the upper one 41 times. Vapour condenses in 5597 layers, and a part of it freezes in 1719. In 5 layers the number of the mixing is above one half. 93 parcels reach the highest level. In the convection scheme 2 columns have shallow convection and 34 deep convection, 17 of them from a level above the lowest two. The cloud of the parcel from the ground is too thick in 11.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUBASEN` | temperature of the parcel | 4800 | 3.77e-15 | 3.63e-12 | 2.00e-1 |
| `CUBASEN` | humidity of the parcel | 4800 | 9.71e-15 | 3.21e-12 | 3.54e-1 |
| `CUBASEN` | cloud water of the parcel | 4800 | 1.19e-12 | 4.19e-10 | 5.98e-2 |
| `CUBASEN` | square of the speed | 4800 | 7.18e-13 | 4.97e-11 | 1.09e-1 |
| `CUBASEN` | CAPE | 80 | 3.68e-13 | 6.85e-11 | 2.66e-2 |
| `CUBASEN` | speed at the cloud base | 80 | 2.69e-13 | 3.49e-11 | 2.96e-2 |

Errors and estimates are divided by the largest value in the column. The routine must also give exactly the same flags (cloud found, cloud of the boundary layer), cloud base, cloud top, departure level and label of each level; the program checks this in every column.

**What it shows.** On these columns the routine computes what the formulas say, up to rounding, and makes the same choices. We put 58 errors into the Lean program, such as another mixing, the freezing left out of the buoyancy, a wrong cloud base level, or the numbers of an earlier parcel lost. The comparison rejected 50. The other eight:

- One can never show: the cloud base pressure of a parcel that is already saturated at the level below. The program takes that level in any case, and it does not return the pressure.
- Two happen only for parcels whose numbers the routine does not return: conditions for a parcel that stops in the very layer where its first cloud water forms.
- Two change no choice here: 50 instead of 60 hPa for the layer where parcels begin with a mean, and the other mix of liquid and ice in the cloud base pressure, which matters only below 0 °C.
- Three do not happen in these columns. The mixing would reach its limit of 1 in layers about 1.4 km deep for parcels from above the ground. For the parcel from the ground it would in layers about 2 km deep, or a few hundred metres inside the clouds of the boundary layer scheme. And the mean ends after two levels if these make up 50 hPa, which they do not here where the mean is used.

With five other sets of random numbers the results agree too.

**What it does not show.** The routine returns the numbers of a parcel only for the 68 from the ground and the 34 of deep convection. The other 444 are tested only by not being chosen and by the largest CAPE. The counts of layers above come from the Lean program and include them. The columns are not states of the atmosphere. The stochastic perturbations and the formulas with `LPHYLIN` were not run.

## `CUASCN` with `CUADJTQ`, `CUBASMCN` and `CUENTR`

- **Fortran:** `cuascn.F90`, which calls `cuadjtq.F90`, `cubasmcn.F90` and `cuentr.F90`, from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Ascent.lean](Ascent.lean) repeats the formulas of `Bjerknes/Physics/Updraught.lean`, `Bjerknes/Physics/ConvectiveRain.lean` and `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly.
- **Columns:** 40 made-up columns with 60 levels, time step 1800 s. A quarter begin as deep convection and half as shallow convection; in the others mid-level convection may begin. Some are dry, in some the updraught runs into warmer air, one cloud begins high up, and in one column the air between the layers is too warm for mid-level convection to go on.
- **Level by level:** each level is computed from the numbers that the Fortran has at the level below. So rounding errors do not grow on the way up in this comparison, and it says nothing about how they grow in the model.

746 levels of ascents. At 139 the limit for the mass flux acts, and at 127 the draught slows down because it is heavier than the air around it. At 24 levels it has the most cloud water that the program allows. 23 ascents end for lack of speed, 6 because the air is too heavy in a stable layer, and 7 because nothing condenses. Mid-level convection is tried 77 times. It ends at once 41 times because nothing condenses, and 30 times because the air is too heavy.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUASCN` | temperature | 2400 | 2.07e-14 | 8.88e-11 | 3.16e-1 |
| `CUASCN` | humidity | 2400 | 2.01e-13 | 9.34e-10 | 1.01e-1 |
| `CUASCN` | cloud water | 2400 | 5.37e-12 | 3.79e-8 | 6.57e-2 |
| `CUASCN` | precipitation in the air | 2400 | 1.29e-12 | 2.14e-9 | 1.45e-1 |
| `CUASCN` | mass flux | 2400 | 2.14e-12 | 2.39e-9 | 4.13e-1 |
| `CUASCN` | freezing | 2400 | 2.20e-14 | 1.94e-12 | 7.44e-1 |
| `CUASCN` | flux of dry static energy | 2400 | 2.16e-12 | 2.42e-9 | 3.20e-1 |
| `CUASCN` | flux of vapour | 2400 | 1.42e-12 | 1.58e-9 | 4.42e-1 |
| `CUASCN` | flux of cloud water | 2400 | 1.54e-12 | 1.73e-9 | 4.48e-1 |
| `CUASCN` | cloud water that leaves | 2400 | 3.91e-12 | 4.35e-9 | 3.36e-1 |
| `CUASCN` | of it liquid | 2400 | 3.91e-12 | 4.35e-9 | 1.68e-1 |
| `CUASCN` | of it ice | 2400 | 2.29e-14 | 3.21e-12 | 1.00e-1 |
| `CUASCN` | new precipitation | 2400 | 3.90e-12 | 4.54e-9 | 2.29e-2 |
| `CUASCN` | air that enters less air that leaves | 2400 | 8.01e-13 | 1.23e-8 | 1.37e-1 |
| `CUASCN` | air that leaves | 2400 | 3.34e-12 | 3.72e-9 | 1.59e-1 |
| `CUASCN` | kinetic energy | 2400 | 3.55e-13 | 1.31e-10 | 2.30e-1 |
| `CUASCN` | temperature around | 2400 | 9.50e-17 | 4.24e-16 | 2.38e-1 |
| `CUASCN` | humidity around | 2400 | 5.02e-17 | 2.49e-16 | 2.49e-1 |
| `CUASCN` | mean speed | 40 | 2.12e-16 | 1.97e-14 | 2.17e-2 |
| `CUASCN` | mass flux at the base | 40 | 5.12e-17 | 8.88e-16 | 1.02e-1 |

Errors and estimates are divided by the largest value in the column. Where the updraught begins and ends, and the type of convection, must agree in each column. Estimates may be up to 1e-7 here: where an updraught has nearly stopped, the square root of its kinetic energy makes rounding errors larger.

**What it shows.** On these columns the four routines together compute what the formulas say, up to rounding. We put 56 errors into the Lean program, such as another limit for the mass flux, the weight of the precipitation left out of the buoyancy, or the kinetic energy of the wrong level. The comparison rejected 50.

**What it does not show.** The other six errors change limits:

- Cloud water becomes precipitation above 0.3 g/kg. A limit of 0.35 is rejected, but one of 0.2 is not.
- The limit of 2 kg per m² and s for the mass flux at the start of mid-level convection acts, but the limit for the layer is smaller.
- Four more limits never act: at most 75 % of the air leaves, at most 40 % enters at the start of mid-level convection, the kinetic energy is at least -1000, and the temperature is between 100 K and 400 K.

Some other limits are tested only roughly. Near -2 K for the buoyancy and -3e-3 K/m for the change of temperature with height, where an ascent in a stable layer ends, other limits such as -1.5 K or -2e-3 K/m give the same numbers. So does another least value of the old kinetic energy where the draught slows down, or zero in place of `RMFCMIN` or `RLMIN`.

The flags `LSCVFLAG` and `KCTOP0` are not compared. The Lean program stops if an ascent passes a level below the one where the air departs, because air departs at the cloud base or below it. The columns are not states of the atmosphere.

## `CUDLFSN` with `CUADJTQ`

- **Fortran:** `cudlfsn.F90`, which calls `cuadjtq.F90`, from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Start.lean](Start.lean) repeats the formulas of `Bjerknes/Physics/Downdraught.lean` and `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly.
- **Columns:** 40 made-up columns with 60 levels, four of them without convection. In some the cloud begins or ends near the level where the static energy of saturated air is smallest, and some have little precipitation or none. Six columns are made for the first and last levels of the two searches.

A downdraught starts in 19 of 40 columns, in 11 of them not at the first level that is looked at. At 66 levels the mixture is not heavier than the air around it, and at 19 there is too little precipitation.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUDLFSN` | temperature | 2400 | 1.96e-16 | 2.44e-15 | 8.23e-2 |
| `CUDLFSN` | humidity | 2400 | 1.06e-15 | 2.22e-14 | 4.80e-2 |
| `CUDLFSN` | mass flux | 2400 | 6.76e-17 | 2.22e-16 | 3.04e-1 |
| `CUDLFSN` | flux of dry static energy | 2400 | 2.96e-16 | 2.96e-15 | 1.11e-1 |
| `CUDLFSN` | flux of vapour | 2400 | 1.07e-15 | 2.26e-14 | 4.73e-2 |
| `CUDLFSN` | evaporation | 2400 | 1.44e-14 | 3.20e-12 | 4.48e-2 |
| `CUDLFSN` | precipitation left | 40 | 1.51e-16 | 2.65e-14 | 4.80e-1 |

Errors and estimates are divided by the largest value in the column. The level at which the downdraught starts, or that none starts, must agree in each column. All other numbers must stay exactly as they were.

**What it shows.** On these columns the two routines together compute what the formulas say, up to rounding. We put 18 errors into the Lean program, such as the level at the cloud top or base included, a search that ends one level earlier or later, the vapour left out of the buoyancy, or another limit for the precipitation. The comparison rejected each of them.

**What it does not show.** The columns are not states of the atmosphere.

## `CUDDRAFN` with `CUADJTQ`

- **Fortran:** `cuddrafn.F90`, which calls `cuadjtq.F90`, from the same commit, unmodified, double precision, same compiler.
- **Lean:** [Descent.lean](Descent.lean) repeats the formulas of `Bjerknes/Physics/Downdraught.lean` and `Bjerknes/Physics/ConvectiveAdjustment.lean` with 200 binary digits after the point, and adds the buoyancy and the kinetic energy. Nothing proves that it repeats them correctly.
- **Columns:** 40 made-up columns with 60 levels; 36 have a downdraught, which starts between levels 12 and 34, and in three of them at level 54, 55 or 56. The updraught and the humidity of the air around are random at each level. The lowest part, where no air enters, begins below level 52.

461 levels of 36 downdraughts. 14 reach the ground. 20 end because they are not heavier than the air around them, and 2 because too little precipitation is left. At 34 levels they take up 30 % of their mass, and at 24 levels the updraught limits them. 3 start in the lowest part, where their mass flux then stays the same.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUDDRAFN` | mass flux | 2400 | 2.95e-13 | 3.22e-10 | 1.14e-1 |
| `CUDDRAFN` | temperature | 2400 | 7.16e-16 | 1.57e-12 | 6.67e-2 |
| `CUDDRAFN` | humidity | 2400 | 7.93e-15 | 2.90e-11 | 1.41e-1 |
| `CUDDRAFN` | flux of dry static energy | 2400 | 2.95e-13 | 3.13e-10 | 3.56e-2 |
| `CUDDRAFN` | flux of vapour | 2400 | 3.14e-13 | 4.51e-10 | 5.28e-2 |
| `CUDDRAFN` | evaporation | 2400 | 3.28e-13 | 1.12e-9 | 5.30e-2 |
| `CUDDRAFN` | air that leaves | 2400 | 2.74e-13 | 1.71e-10 | 3.76e-2 |
| `CUDDRAFN` | kinetic energy | 2400 | 4.39e-13 | 7.09e-10 | 1.69e-2 |
| `CUDDRAFN` | precipitation left | 40 | 2.70e-13 | 2.30e-10 | 1.99e-1 |

Errors and estimates are divided by the largest value in the column. The estimates may be up to 1e-8 here: the buoyancy is a small difference of temperatures and decides how much air enters, so rounding errors grow from level to level. Above the start, below the end, and in the columns without a downdraught, the values must stay exactly as they were.

**What it shows.** On these columns the two routines together compute what the formulas say, up to rounding. We put 15 errors into the Lean program, such as another limit for the air that enters, no weight of the rain, or a mass flux from the wrong level. The comparison rejected each of them.

**What it does not show.** The columns are not states of the atmosphere, and the downdraughts start from made-up values, not from `CUDLFSN`. Only two of them end for lack of precipitation. The program keeps the temperature between 100 K and 400 K and divides by a mass flux of at least 1e-8; neither limit acts here. Nor do the cap on the vapour pressure and the limits of the kinetic energy: at least zero, and a drag of at most 1. `PDMFDE` was not compared.

## `CUMASTRN`, up to the call of `CUFLXN`

- **Fortran:** `cumastrn.F90` from the same commit, unmodified, double precision, same compiler, with the real routines that it calls. Seven of them are compiled under other names, so that routines of the driver can write down what goes in and out.
- **Lean:** [Closure.lean](Closure.lean) repeats the formulas of `Bjerknes/Physics/ConvectiveClosure.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. What `CUININ`, `CUBASEN`, `CUASCN`, `CUDLFSN` and `CUDDRAFN` return is taken from the Fortran; `CUASCN` can change the values between the layers, and the first guess uses them after that, which makes no difference at the cloud base in these columns. Some parts are written in this file only: the first guess, the type of the convection, the energy that the layer below the cloud receives, the warming at each level, the distance between the grid points from the area, the CAPE and its corrections, the excess of energy in the draughts with the part of the downdraught in it, the mass flux of mid-level convection, the limits for each layer, which levels and fluxes the factors apply to, where the downdraught starts, and when a cloud at the lowest levels is given up.
- **Columns:** four runs of 40 made-up columns with 60 levels, and time steps of 400, 1200, 3600 and 400 s. The air is that of the comparison of `CUBASEN`, changed so that downdraughts and mid-level convection form too. The distances between the grid points are from 50 m to 320 km. In the last run clouds up to 600 hPa deep count as shallow, not 200 hPa, because thinner clouds seldom have a downdraught here.
- **Options:** the defaults, without stochastic perturbations, tracers and lightning.

After the ascent 90 columns have deep convection, 36 shallow and 18 mid-level convection, and 43 have a downdraught. Of the deep ones, the departure level is in the lowest 50 hPa in 22 over land and 30 over sea. The air is close to saturation in 19, and rises very fast in 10 of these. At least 5 % of the CAPE counts: that decides in 12, and the upper limit in 12. The time scale is at its lower limit in 9 and at its upper limit in 21. The mass flux has its least value in 0. In 5 shallow columns the other value of the energy replaces a small one. The final limits act at the cloud base or below in 0 columns and above it in 13. A cloud at the lowest levels is given up in 0.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUMASTRN` | first guess | 160 | 2.60e-16 | 1.44e-14 | 1.67e-1 |
| `CUMASTRN` | mass flux, updraught | 9600 | 9.14e-15 | 4.18e-13 | 2.22e-1 |
| `CUMASTRN` | heat flux, updraught | 9600 | 9.14e-15 | 4.18e-13 | 2.17e-1 |
| `CUMASTRN` | vapour flux, updraught | 9600 | 9.07e-15 | 4.18e-13 | 2.28e-1 |
| `CUMASTRN` | cloud water flux | 9600 | 9.11e-15 | 4.18e-13 | 2.40e-1 |
| `CUMASTRN` | rain made in the updraught | 9600 | 9.04e-15 | 4.18e-13 | 2.40e-1 |
| `CUMASTRN` | cloud water that leaves | 9600 | 9.14e-15 | 4.18e-13 | 2.15e-1 |
| `CUMASTRN` | liquid part | 9600 | 9.08e-15 | 4.18e-13 | 2.15e-1 |
| `CUMASTRN` | ice part | 9600 | 9.09e-15 | 1.45e-13 | 2.21e-1 |
| `CUMASTRN` | air that leaves the updraught | 9600 | 9.07e-15 | 4.18e-13 | 2.29e-1 |
| `CUMASTRN` | mass flux, downdraught | 9600 | 9.04e-15 | 1.02e-13 | 1.53e-1 |
| `CUMASTRN` | heat flux, downdraught | 9600 | 9.04e-15 | 1.02e-13 | 1.50e-1 |
| `CUMASTRN` | vapour flux, downdraught | 9600 | 9.08e-15 | 1.02e-13 | 1.47e-1 |
| `CUMASTRN` | evaporation in the downdraught | 9600 | 9.12e-15 | 1.02e-13 | 1.61e-1 |
| `CUMASTRN` | air that leaves the downdraught | 9600 | 9.12e-15 | 1.02e-13 | 1.32e-1 |

Errors and estimates are divided by the largest value in the column. The type of the convection, the flag for it and the highest level of the downdraught must agree exactly, and so must the first type and flag.

**What it shows.** On these columns the routine computes what the formulas say, up to rounding. We put 82 errors into the Lean program, such as another limit for the time scale, the downdraught left out of the warming, a wrong level in the CAPE, or a flux that is not scaled. The comparison rejected 64. Of the other 18, 14 concern cases that do not happen in these columns; they are listed below. Four have no effect here:

- The least distance of 100 m between the grid points: below it the time scale is at its upper limit anyway.
- The limit for the correction by the air below the cloud, at twice the CAPE. It acts in one column, where at least 5 % of the CAPE counts in any case.
- The limit for the layer in shallow convection: the final limits for the updraught do the same. Only a downdraught would show the difference.
- The air that leaves the downdraught at its start is set to zero, but it is zero already.

**What it does not show.** The columns are not states of the atmosphere. What `CUMASTRN` does after the call of `CUFLXN` is the subject of the next section. The options `LMFWSTAR`, `LMFCUCA` and `RMFADVW` and the other values of `RCAPDCYCL` were not run, and shallow convection was never switched off by `LDSHCV`. In these columns some limits never act: the absolute limit of 2 kg/m²/s, the least values of the mass flux, of the warming, of the final factor and of the excess of energy, both in the first guess and after, the upper limits for mid-level convection, and the limit for the depth of the boundary layer over sea. The cloud always begins at least 1500 m²/s² above the ground in mid-level convection, the downdraught always starts below the top of the updraught, no cloud grows from shallow to deep in the ascent, and none is given up for lying at the lowest levels.

## `CUMASTRN`, after the call of `CUFLXN`

- **Fortran:** the same program and the same run as in the section before. It writes a second file.
- **Lean:** [Rest.lean](Rest.lean) repeats the formulas of `Bjerknes/Physics/WindInDraughts.lean`, `DetrainmentCorrection.lean` and `ConvectiveMomentum.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. What `CUFLXN`, `CUDTDQN` and `CUDUDV` return is taken from the Fortran, and so are the temperature, humidity and cloud water of the draughts from `CUASCN` and `CUDDRAFN` and the level where the air departs. Some parts are written in this file only: the mass flux at the start of the downdraught, which the program makes 0.3 times the one at the next level where the downward flux of vapour is more than 0.3 times the one there (`newStart` in `ConvectiveFluxes.lean`); the precipitation that forms in each layer, from the fluxes of rain and snow; the temperature and humidity of the draughts below the cloud base and the whole fluxes of heat and vapour, which the implicit solution needs; where cloud water that leaves and air that leaves are set to zero; the wind at the cloud base and at the start of the downdraught, the one of the downdraught below the cloud base; how the mass flux of the downdraught for the momentum decreases from there to the ground; the levels to which each step applies; and what the routine returns for other parts of the model, which are the excess of temperature and humidity in the air that leaves, the rates per metre of height, the rain and snow in the air, and the dissipation.
- **Columns and options:** those of the section before. But the driver changes some of what `CUFLXN` returns, so that more cases happen: in five of eight columns it multiplies the cloud water that leaves by 10, 3 or -1, in every third column it adds to the air that leaves the downdraught where there is none, and where there is no convection it lets air leave the updraught. Without this the correction against negative humidity only acts at 11 levels, where it always doubles the cloud water that leaves, and this water is never negative.

144 columns have convection. By more than rounding, the correction of the air that leaves acts at 17 levels in the updraught and at 0 in the downdraught. The mass flux at the start of the downdraught is made smaller in 43 columns. The correction against negative humidity doubles the cloud water that leaves at 11 levels and increases it by less at 147. At 595 levels this water is set to zero. In 71 columns the mass flux is reduced for the momentum.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUMASTRN` | mass flux, updraught | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | mass flux, downdraught | 9600 | 2.03e-17 | 1.62e-16 | 1.97e-1 |
| `CUMASTRN` | whole heat flux, updraught | 9600 | 2.68e-16 | 7.67e-16 | 4.22e-1 |
| `CUMASTRN` | whole heat flux, downdraught | 9600 | 2.61e-16 | 8.81e-16 | 4.34e-1 |
| `CUMASTRN` | whole vapour flux, updraught | 9600 | 1.58e-16 | 6.59e-16 | 4.85e-1 |
| `CUMASTRN` | whole vapour flux, downdraught | 9600 | 1.72e-16 | 7.84e-16 | 4.67e-1 |
| `CUMASTRN` | cloud water flux | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | precipitation that forms | 9600 | 2.46e-15 | 8.72e-15 | 3.80e-1 |
| `CUMASTRN` | temperature of the updraught | 9600 | 9.72e-17 | 2.26e-16 | 4.60e-1 |
| `CUMASTRN` | humidity of the updraught | 9600 | 1.27e-16 | 3.83e-16 | 4.44e-1 |
| `CUMASTRN` | cloud water that leaves | 9600 | 1.87e-16 | 2.31e-15 | 1.64e-1 |
| `CUMASTRN` | liquid part | 9600 | 1.66e-16 | 2.44e-15 | 1.95e-1 |
| `CUMASTRN` | ice part | 9600 | 1.52e-16 | 1.78e-15 | 2.19e-1 |
| `CUMASTRN` | mass flux for the momentum, updraught | 9600 | 2.59e-16 | 1.33e-15 | 2.47e-1 |
| `CUMASTRN` | mass flux for the momentum, downdraught | 9600 | 2.28e-16 | 2.64e-15 | 1.77e-1 |
| `CUMASTRN` | wind of the updraught, `ZUU` | 9600 | 4.90e-16 | 1.38e-11 | 3.55e-1 |
| `CUMASTRN` | wind of the updraught, `ZVU` | 9600 | 5.42e-16 | 1.63e-11 | 3.59e-1 |
| `CUMASTRN` | wind of the downdraught, `ZUD` | 9600 | 2.17e-16 | 1.25e-7 | 4.20e-1 |
| `CUMASTRN` | wind of the downdraught, `ZVD` | 9600 | 2.47e-16 | 1.77e-7 | 4.73e-1 |
| `CUMASTRN` | energy lost by friction | 160 | 6.32e-16 | 1.08e-14 | 1.19e-1 |
| `CUMASTRN` | rate of change of temperature | 9600 | 1.12e-16 | 2.05e-15 | 4.48e-1 |
| `CUMASTRN` | excess humidity that leaves | 9600 | 3.39e-16 | 2.16e-15 | 3.00e-1 |
| `CUMASTRN` | excess temperature that leaves | 9600 | 5.80e-15 | 1.73e-14 | 4.10e-1 |
| `CUMASTRN` | air that leaves the updraught | 9600 | 2.32e-16 | 1.33e-15 | 2.97e-1 |
| `CUMASTRN` | air that leaves the downdraught | 9600 | 1.84e-16 | 1.08e-15 | 2.89e-1 |
| `CUMASTRN` | mass flux returned, updraught | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | mass flux returned, downdraught | 9600 | 2.03e-17 | 1.62e-16 | 1.97e-1 |
| `CUMASTRN` | cloud water in the updraught | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | heat from phase changes | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | rain for the cloud scheme | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | snow for the cloud scheme | 9600 | 0 | 0 | 0 |
| `CUMASTRN` | rain in the air | 9600 | 1.01e-15 | 8.31e-15 | 5.02e-1 |
| `CUMASTRN` | snow in the air | 9600 | 5.31e-16 | 9.01e-15 | 5.89e-2 |
| `CUMASTRN` | dissipation | 9600 | 6.83e-16 | 4.77e-15 | 1.60e-1 |

Errors and estimates are divided by the largest value in the column. The estimate for the wind in the downdraught is large where its mass flux is small, because the program divides by it; for the wind the program allows estimates up to 1e-6, otherwise up to 1e-11. The temperature and humidity of the updraught down to the cloud base, its cloud water, the heat from phase changes, and the rain and snow for the cloud scheme come from other routines. For them the table only shows that they are kept in the cloud and reset elsewhere.

**What it shows.** On these columns the routine computes what the formulas say, up to rounding. We put 66 errors into the Lean program, such as another level for the wind around, a limit for the momentum that is three times as large, a flux that is not scaled, or a wrong power for the snow. The comparison rejected 53. The other 13 have no effect here:

- Three remove a least value that never acts.
- Six change the levels to which a step applies, or whether it applies without a downdraught, where the quantities are zero or change only by rounding.
- One lets downdraughts start at level 2, which never happens.
- One takes the mass flux in place of the flux of vapour in the condition at the start of the downdraught. Both conditions hold in all 43 columns.
- Two leave out a condition or a step whose effect a later step removes: the correction for cloud water that is not positive, and setting the air that leaves to zero where there is no convection.

**What it does not show.** The columns are not states of the atmosphere. Only the default implicit solution for heat, vapour and momentum was run, without tracers and lightning. The routine also returns the rates of change of humidity and wind and the fluxes of rain and snow, which `CUFLXN`, `CUDTDQN` and `CUDUDV` compute; they are not compared again. The correction of the air that leaves acts on the updraught only in the layer above the cloud, where no wind is computed, and on the downdraught only by rounding. No downdraught starts at the top of the cloud or above it, the least values of 1e-8 and 1e-15 kg/m²/s never act for the updraught, and neither does that for the sum in the heat from friction. Only two columns have mid-level convection with a downdraught.

## `CUCALLN` and `CUCCDIA`

- **Fortran:** `cucalln.F90`, `cuccdia.F90` and `satur.F90` from the same commit, unmodified, double precision, same compiler, with the whole scheme below them. `CUMASTRN` is compiled under another name, so that a routine of the driver can write down what goes in and out.
- **Lean:** [Call.lean](Call.lean) repeats the formulas of `Bjerknes/Physics/ConvectionOutput.lean` and `Saturation.lean` with 200 binary digits after the point. Nothing proves that it repeats them correctly. What `CUMASTRN` returns is taken from the Fortran. Some parts are written in this file only: the state after the rates of change of the other processes, with a humidity of at least 1e-8; the level from which the humidity at saturation is computed, above which the routine hands over the humidity itself; the heat fluxes of rain and snow, and the zeros at the top; and that `CUCCDIA` changes nothing without convection or before a step with radiation, replaces what it keeps if radiation is computed in every step, and else adds to it, divided by the number of steps between.
- **Columns:** four runs of the 40 columns of the comparison of `CUBASEN` with made-up rates of change, and time steps of 900 and 3600 s. In the first run radiation is computed in every step, and what `CUCCDIA` keeps starts with values that it must replace. The others are the steps 0, 1 and 3 with radiation in every fourth step, and what `CUCCDIA` keeps goes from one to the next. In the last two runs the pressure for the fluxes differs by up to 0.2 % from the one for the scheme, as in the model, where the pressure at the ground changes in the step.
- **Options:** the defaults, without stochastic perturbations, tracers and lightning.

In 482 layers the program raises the humidity to its least value. In 111 columns `CUCCDIA` changes what it keeps, and in 101 of these more vapour condenses than precipitation falls. In the first two runs the largest flux of vapour at the ground is 7.44e1 mm per day, where 6.89e2 mm per day of precipitation fall. In 15 columns of these runs a part of it is water that the correction against negative humidity loses, and 18 columns have convection without ice.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CUCALLN` | temperature | 9600 | 9.96e-17 | 2.23e-16 | 4.98e-1 |
| `CUCALLN` | humidity | 9600 | 1.05e-16 | 2.35e-16 | 4.85e-1 |
| `CUCALLN` | wind, `ZUP1` | 9600 | 6.37e-17 | 2.25e-16 | 4.88e-1 |
| `CUCALLN` | wind, `ZVP1` | 9600 | 9.73e-17 | 2.26e-16 | 4.98e-1 |
| `CUCALLN` | humidity at saturation | 9600 | 3.66e-15 | 2.82e-14 | 4.66e-1 |
| `CUCALLN` | rate of change, temperature | 9600 | 1.09e-16 | 2.22e-16 | 5.00e-1 |
| `CUCALLN` | rate of change, humidity | 9600 | 9.59e-17 | 2.22e-16 | 4.99e-1 |
| `CUCALLN` | rate of change, wind `U` | 9600 | 9.75e-17 | 2.22e-16 | 4.90e-1 |
| `CUCALLN` | rate of change, wind `V` | 9600 | 1.00e-16 | 2.22e-16 | 4.98e-1 |
| `CUCALLN` | vapour flux | 9760 | 1.28e-15 | 2.85e-14 | 2.75e-1 |
| `CUCALLN` | flux of dry static energy | 9760 | 6.39e-15 | 1.33e-13 | 1.77e-1 |
| `CUCALLN` | heat flux of the rain | 9760 | 1.06e-16 | 2.22e-16 | 4.85e-1 |
| `CUCALLN` | heat flux of the snow | 9760 | 9.99e-17 | 2.22e-16 | 4.95e-1 |
| `CUCALLN` | stress, `PSTRCU` | 9760 | 6.38e-16 | 2.14e-14 | 2.14e-1 |
| `CUCALLN` | stress, `PSTRCV` | 9760 | 9.05e-16 | 2.61e-14 | 2.35e-1 |
| `CUCALLN` | liquid handed over | 9760 | 5.65e-16 | 8.71e-15 | 4.25e-1 |
| `CUCALLN` | ice handed over | 9760 | 4.34e-16 | 1.02e-14 | 3.94e-1 |
| `CUCCDIA` | precipitation | 160 | 2.28e-16 | 2.71e-15 | 2.45e-1 |

Errors and estimates are divided by the largest value in the column. The top and the base that `CUCCDIA` keeps must agree exactly. In each column of the first two runs the program also checks the flux of vapour at the ground against `vapourFlux_ground`, up to 1e-15 kg per m² and s, and in the columns with convection without ice the sum of both fluxes against `energyFlux_ground`, with the latent heat of the water that the correction loses.

Of 40 deliberate errors in the program for the comparison it finds 38. The other two change nothing in these columns: a limit of 1 instead of 1/2 for the saturation, which never acts, and no zeros set at the top, where the fluxes are zero anyway.

**What it does not show.** The columns are not states of the atmosphere, and how large the flux of vapour at the ground is in the model is not known from them. The branch without the cloud scheme, which calls `CUSTRAT`, was not run. Of what `CUCALLN` hands over to `CUMASTRN` only the temperature, humidity, wind and humidity at saturation are compared. The upper limit of the saturation never acts. Radiation in every step and in every fourth step was tried, nothing else. `CUCALLN` declares what `CUCCDIA` keeps as `INTENT(OUT)`, so by the Fortran standard the old values are lost; with this compiler they stay.

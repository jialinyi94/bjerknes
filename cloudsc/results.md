# Limiter and solver of the cloud scheme of OpenIFS: recorded result

- **Fortran:** `cloudsc.F90` with its setup `sucldp.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, double precision. File list: [openifs.sha256](openifs.sha256). [build.sh](build.sh) adds calls to `cloudsc.F90` that write arrays from inside it and, for state 3 only, replace one array. It checks that the file without these lines is the original.
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Part compared:** sections 5.2.1 and 5.2.2 of the code: the limiter of the explicit exchanges between liquid, ice, rain, snow and vapour, the implicit solve, and the removal of small amounts.
- **Lean:** [Cloudsc.lean](Cloudsc.lean) evaluates `limitInOrder`, `cloudMatrix`, `eliminate` and `resetSmall` with fractions. Each of the three steps starts from exactly the numbers that the Fortran has before it. The program stores what it computes more than once. It contains proofs that this gives the same as `limitInOrder` and `eliminate`.
- **Settings:** the defaults, as `SUCLDP` computes them. The highest layer in which the scheme works follows from the pressure in the first column.
- **State 1:** the state and rates that come with `ecmwf-ifs/dwarf-p-cloudsc` at `f7ba9f85ebd91c710496c680db037f3d46f8e82b`: 100 columns with 137 levels, time step 3600 s. File list: [data.sha256](data.sha256). The data lack some inputs of this version: convective water is divided into liquid and ice by temperature, the rates of rain and snow from the dynamics are zero, and the strength of the inversion, which affects how fast cloud edges evaporate, is 5 K. The rates before the scheme are those called `TENDENCY_CML` in the data.
- **State 2:** the same 10 K warmer, with twice the vapour, 20 times the cloud water, snow and convective water, and with rain.
- **State 3:** as state 2 with little vapour, and with random exchanges in place of those that the scheme computes. Several kinds of water cannot afford their losses at once.
- **Points:** every fifth column, and the layers in which the scheme works, 15 to 137: 2460 points for each state.
- **Repeat it:** `cloudsc/run.sh WORK_DIR`. CI does so when these files change.

All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `CLOUDSC` | exchanges after the limiter | 184500 | 2.14e-16 | 2.25e-12 | 7.66e-2 |
| `CLOUDSC` | solution: liquid | 7380 | 2.17e-16 | 1.81e-14 | 7.82e-2 |
| `CLOUDSC` | solution: ice | 7380 | 1.99e-16 | 4.96e-15 | 8.65e-2 |
| `CLOUDSC` | solution: rain | 7380 | 2.53e-16 | 1.01e-14 | 8.38e-2 |
| `CLOUDSC` | solution: snow | 7380 | 2.46e-16 | 6.31e-15 | 7.45e-2 |
| `CLOUDSC` | solution: vapour | 7380 | 9.22e-17 | 4.54e-15 | 6.09e-2 |
| `CLOUDSC` | after removal of small amounts: vapour | 7380 | 6.59e-17 | 5.71e-16 | 1.81e-1 |
| `CLOUDSC` | after removal of small amounts: others | 29520 | 0 | 0 | 0 |

Errors and estimates are divided by the largest value in the column, over all points of a state. The estimates are multiples of the rounding error, chosen to be safe; they are not proved. The run fails if an error exceeds its estimate. Where the limiter has nothing to do, its estimate is zero.

| | State 1 | State 2 | State 3 |
|---|---:|---:|---:|
| Points where the limiter acts | 509 | 519 | 2088 |
| Points where small amounts are removed | 182 | 88 | 534 |
| Furthest below zero after the limiter, kg/kg | 1.4e-21 | 1.0e-14 | 1.5e-5 |
| Largest change of the water budget of a layer by the removal, kg/kg | 5.1e-16 | 1.2e-13 | 7.4e-6 |

**What it shows.** On these cases this part of `CLOUDSC` computes what the definitions in Lean say, up to rounding. In states 1 and 2 the theorem that no kind falls below zero by more than 1e-14 (`cloudLimiter_ge`) applies at all points: what one kind gains another loses, only the exchanges listed in Lean occur, and the vapour can afford its losses. The theorem also needs the kinds in exact order. At 5 points rounding exchanges two of them. The program checks that the exact order gives the same result. State 2 comes within rounding of the bound of 1e-14. State 3 does not meet them, and there the limiter leaves amounts far below zero, as the counterexample in Lean shows can happen.

We also tried 15 wrong formulas in the Lean program: no limiter; three wrong orders or a kind left out; a limit of 1e-13; gains not reduced; no falling; exchanges transposed; no convective sink; exchanges from before the limiter; no source from outside; small amounts given to ice, removed below 1e-15 or 1e-13, or not removed. The comparison rejected each of them. States 1 and 2 alone do not show in which order the limiter treats the kinds: there every order gives the same. State 3 was added for this.

**What it does not show.** That the vapour can afford its losses is hardly tested: it loses anything at 67 points only, all in state 1 and at most 0.2 %. The data have no convective downdraughts, which could make it lose more. Apart from the collection of rain below, the rest of `CLOUDSC` is not compared, and its results were not checked against the reference results of the data, which come from another version. That the theorem applies in these two states does not prove that it always does. The surrounding modules are stand-ins written for this project.

**A change proposed upstream.** At the end of `CLOUDSC`, the diagnostic fluxes of rain and snow (`PFSQRF`, `PFSQSF`, `PFCQRNG`, `PFCQSNG`) are summed from the top down, but each step starts from the flux of liquid or ice at the level above instead of their own. As far as we can tell from the code, only the optional budget output (DDH) reads them, so we expect no effect on forecasts. Neither the definitions in Lean nor this comparison use them. We have proposed a change ([ecmwf-ifs/openifs#37](https://github.com/ecmwf-ifs/openifs/pull/37)); ECMWF has not answered yet. That each flux should continue from its own value is our reading. On state 1, `PFSQSF`, which sums the changes of snow by the scheme and is not the snowfall, reaches 0.65 mm per day when summed from its own increments. The present code differs from this by up to 0.50 mm per day. With the change, the four fluxes equal the sums of their own increments up to rounding, and all other output is bitwise the same, in `main` and 48r1.1, in double and single precision, on two states ([code](https://github.com/jialinyi94/bjerknes/tree/a96a1068ebbe27c3e6e555666f6f17fe523aca99/fluxtest), [test run](https://github.com/jialinyi94/bjerknes/actions/runs/53164002735)). The full model was not run.

**A second change proposed upstream.** At or below 0 °C, snow and ice collect rain (`ZPSACR`, `ZPIACR`), except below a place where freezing began. Apart from the air density, the formula in `CLOUDSC` is the integral of the collected mass over the sizes of both, per volume of air (`Bjerknes/Physics/RainCollection.lean`). For a mass per mass of air it should be divided by the density. The code multiplies by it. We have proposed a change ([ecmwf-ifs/openifs#38](https://github.com/ecmwf-ifs/openifs/pull/38)); ECMWF has not answered yet. That the numbers of drops and particles are per volume of air is our reading of the code. The data have no rain, so `CLOUDSC` was also run with made-up rain and snow and compared with the integral, computed in Python and not with the Lean definition, at air densities from 0.62 to 1.36 kg per m³. The present code gives 0.38 to 1.84 times the correct value, and with the change it agrees up to rounding, in `main` and 48r1.1, in double and single precision, with steps of 3600 s and 900 s. Without rain all output is bitwise the same ([code](https://github.com/jialinyi94/bjerknes/tree/ac7a2eb93b11850e33f433b1f04002a627c2b97f/accretiontest), [test run](https://github.com/jialinyi94/bjerknes/actions/runs/53181850728)). With 0.1 g per kg each of rain and snow, as means over the grid box, practically all rain would be collected in a step either way, and the error is hidden. With 0.01 g per kg it is not hidden at most of the points. The change would affect forecasts. We do not know by how much, and the full model was not run.

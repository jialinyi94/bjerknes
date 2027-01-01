# Cloud routines of OpenIFS: recorded result

- **Fortran:** `satur.F90`, `cloud_supersatcheck.F90`, `cloud_satadj.F90` and `qnegat.F90`, `ecmwf-ifs/openifs` at `91bac08fda7c75d984332f480a5f3babf5d47299`, unmodified, double precision. File list: [openifs.sha256](openifs.sha256).
- **State:** the input that comes with `ecmwf-ifs/dwarf-p-cloudsc` at `f7ba9f85ebd91c710496c680db037f3d46f8e82b`: 100 columns with 137 levels, time step 3600 s. File list: [data.sha256](data.sha256).
- **Compiler:** GNU Fortran 13.3.0, `-O2`, on GitHub's `ubuntu-24.04` image.
- **Lean:** [Cloud.lean](Cloud.lean) evaluates `repaired` with fractions, on exactly the numbers that the Fortran read, and adds up the flux itself, one layer after the other. The definitions behind `SATUR`, `CLOUD_SUPERSATCHECK` and `CLOUD_SATADJ` contain the exponential function. For them the program repeats the formulas with 200 binary digits after the point.
- **Cases for `SATUR`:** the temperatures in the data with the mixture of liquid and ice of the cloud scheme and with that of convection, and with the former also 20 K more.
- **Cases for `CLOUD_SUPERSATCHECK`**, each with both ways to divide new cloud into liquid and ice: the state that the rates in the data lead to; the same 20 K warmer with five times the vapour; the same with one and a half times the vapour; and a made-up state for the limits in the routine. In the last one there is air colder than 160 K, cloudy area below 0 and above 1, condensation that warms the air beyond -38 °C, pressure so low that the cap of 1/2 acts, and humidity above saturation by less and by more than the threshold of 10⁻¹⁴.
- **Cases for `QNEGAT`:** rates that make humidity negative in every third layer, and rates that make it negative in several layers in a row, where the layer below them has enough until it gives water to them, in half of the columns down to the lowest layer.
- **Cases for `CLOUD_SATADJ`:** the state in the data with its rates of change; the same with the rates of liquid and ice from the dynamics only; the same with made-up forcing by turbulence and convection, which the data do not contain, and five times the vertical velocity; and a made-up state for the limits in the routine. In the last one there is air colder than 160 K, air that the rates cool from above to below -38 °C, and cloudy area that the rates take above 1 and below 0.
- **Repeat it:** `cloud/run.sh WORK_DIR`. CI does so when these files change.

The check for supersaturation acts at 21 points of the state in the data, 1829 of the warmer and moister one, 3501 of the moister one, and 8178 of the one for the limits, of 13,700 each. `CLOUD_SATADJ` changes the vapour at 1660, 1514, 2215 and 12,300 points of its four states. In the 14 layers at the top it does nothing by design. All errors are within the rounding estimate.

| Routine | Quantity | Numbers | Largest error | Largest estimate | Error / estimate |
|---|---|---|---|---|---|
| `SATUR` | humidity | 27400 | 4.25e-15 | 3.33e-14 | 1.50e-1 |
| `SATUR` | humidity, convection | 13700 | 4.25e-15 | 3.33e-14 | 1.50e-1 |
| `CLOUD_SUPERSATCHECK` | temperature | 109600 | 6.48e-12 | 2.65e-11 | 2.80e-1 |
| `CLOUD_SUPERSATCHECK` | vapour | 109600 | 6.48e-12 | 2.49e-11 | 2.98e-1 |
| `CLOUD_SUPERSATCHECK` | cloudy area | 109600 | 1.78e-15 | 1.26e-12 | 1.13e-1 |
| `CLOUD_SUPERSATCHECK` | liquid | 109600 | 2.75e-12 | 3.70e-10 | 1.91e-1 |
| `CLOUD_SUPERSATCHECK` | ice | 109600 | 6.48e-12 | 2.49e-11 | 2.98e-1 |
| `QNEGAT` | change of the rate | 27400 | 9.39e-15 | 1.62e-12 | 6.49e-3 |
| `QNEGAT` | flux | 27400 | 2.46e-15 | 3.45e-12 | 1.06e-2 |
| `CLOUD_SATADJ` | temperature | 54800 | 1.89e-13 | 3.42e-7 | 1.78e-1 |
| `CLOUD_SATADJ` | vapour | 54800 | 1.89e-13 | 2.84e-7 | 1.89e-1 |
| `CLOUD_SATADJ` | cloudy area | 54800 | 6.98e-13 | 6.70e-10 | 1.79e-1 |
| `CLOUD_SATADJ` | liquid | 54800 | 1.89e-13 | 2.84e-7 | 1.30e-1 |
| `CLOUD_SATADJ` | ice | 54800 | 5.40e-13 | 4.92e-7 | 1.89e-1 |

Errors and estimates are divided by the largest value in the column, for `CLOUD_SATADJ` by the largest in all columns. Its estimates are large where new cloud forms although the humidity at saturation changes little: that change is a small difference of two nearly equal numbers, so its relative rounding error is large. The estimates are multiples of the rounding error, chosen to be safe; they are not proved. The run fails if an error exceeds its estimate. Where the definition of the check for supersaturation gives zero, the estimate is zero.

**What it shows.** On these cases the four routines compute what the definitions in Lean say, up to rounding.

**What it does not show.** Nothing proves that the program repeats the formulas of `Saturation.lean`, `SupersaturationCheck.lean` and `SaturationAdjustment.lean` correctly. In the unchanged state the check for supersaturation acts at 21 points only; most tests of it use changed or made-up states. `SATUR` was not run for the simplified physics (`LDPHYLIN`). The surrounding modules are stand-ins written for this project.

The definition of `CLOUD_SATADJ` takes the forcing (`ZDTFORCE`, `ZDQFORCE`) and the critical relative humidity (`ZRHC`) as given. The program computes them itself, as the routine does. The workflow also keeps the results of `CLOUD_SATADJ` in single precision. They are not compared with anything here.

**A change proposed upstream.** The last lines of `CLOUD_SATADJ` remove negative liquid and ice. They add an amount to a rate of change without dividing by the time step, which the same lines in `CLOUDSC` do. The definition and this comparison follow the routine as it is. We have proposed a change ([ecmwf-ifs/openifs#36](https://github.com/ecmwf-ifs/openifs/pull/36)); ECMWF has not answered yet. With rates of liquid and ice from the dynamics only, these lines act on rounding errors alone. They then leave at most 3.3e-9 kg/kg in single precision, and with the change 4.5e-13 kg/kg ([test run](https://github.com/jialinyi94/bjerknes/actions/runs/53143523063)).

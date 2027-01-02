# Bjerknes

A Lean 4 library of meteorology. It starts from basic atmospheric physics and works towards the dynamical core of OpenIFS and incremental 4D-Var data assimilation.

**Status:** early development. The first topic is a single column of air: pressure and geopotential from surface pressure and layer temperatures. The library derives the discrete formulas of OpenIFS from hydrostatic balance and the gas law, and proves their ordering, their error in an isothermal atmosphere, and three exact identities. Two unmodified OpenIFS routines agree with these formulas up to rounding on 64 synthetic cases ([results](compare/results.md)). A second discretisation, with temperature linear in pressure within each layer, keeps the column energy identity and is exact where the OpenIFS scheme is not; this is a result about one column, not about a forecast model. See [the design](docs/design.md) for the scope, and for what is not claimed.

## Progress towards OpenIFS

With its default settings, one time step of OpenIFS reaches 245 computational routines, and 28 setup routines build the matrices it uses. The wave model, which is off by default, adds 29 and 15 ([map](docs/openifs-map.md), [list](docs/openifs-routines.tsv)).

| | Routines | Defined | Properties proved | Matched with Fortran |
|---|---:|---:|---:|---:|
| Step, dynamical core | 75 | 66 | 61 | 58 |
| Setup operators | 28 | 19 | 18 | 8 |
| Step, physics | 170 | 33 | 29 | 33 |
| Waves, step | 29 | 0 | 0 | 0 |
| Waves, setup | 15 | 0 | 0 | 0 |

"Matched" means that the unmodified Fortran and the definition in Lean give the same numbers up to rounding, on the cases we ran (results for the [vertical operators](vertical/results.md), the [solver](solver/results.md), the [spectral transform](transform/results.md), the [interpolation](advection/results.md), the [cloud routines](cloud/results.md), the [convection](convection/results.md), the [turbulence](turbulence/results.md) and the [surface](surface/results.md) as far as they are written here, the [coupling](coupling/results.md) of physics and dynamics and the [dry steps](step/results.md)). The limiter and the solver inside the [cloud scheme](cloudsc/results.md) were compared too, with lines added to the Fortran that write its arrays. They are a part of one routine and do not count.

The default vertical scheme uses finite elements. The library proves exactly when such a scheme converts energy without error within one column, as the finite-difference scheme does, and that the OpenIFS construction does not in its smallest case, two layers ([details](docs/openifs-map.md#vertical)).

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), then run:

```
lake exe cache get
./check.sh
```

To repeat the comparisons with OpenIFS, which also need `gfortran`, LAPACK, `python3` and `curl`, and `git` and `cmake` for the spectral transform:

```
compare/run.sh WORK_DIR    # version 1, layer sums
vertical/run.sh WORK_DIR   # default branch, finite elements
solver/run.sh WORK_DIR     # implicit Coriolis terms and pentadiagonal solver
transform/run.sh WORK_DIR  # spectral transform library
advection/run.sh WORK_DIR  # interpolation at departure points
cloud/run.sh WORK_DIR      # saturation, its adjustment, supersaturation and negative humidity
convection/run.sh WORK_DIR # convection: final fluxes, precipitation and tendencies
turbulence/run.sh WORK_DIR # turbulence: mixing of the wind, drag of small hills, height of the boundary layer, strength of mixing, mixing of heat and water, updraughts
surface/run.sh WORK_DIR    # surface: energy balance and skin temperature
coupling/run.sh WORK_DIR   # coupling of physics and dynamics
cloudsc/run.sh WORK_DIR    # limiter and solver of the cloud scheme
```

## Name

In 1904 Vilhelm Bjerknes argued that a forecast needs two things: the present state of the atmosphere and the laws by which it changes. Today these are data assimilation and the forecast model. Jacob Bjerknes later linked El Niño to the tropical circulation and to mid-latitude weather.

This is an independent project. It is not affiliated with the Bjerknes Centre for Climate Research in Bergen, ECMWF or JCSDA.

## License

Apache-2.0. See [LICENSE](LICENSE).

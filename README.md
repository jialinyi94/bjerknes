# Bjerknes

A Lean 4 library of meteorology. It starts from basic atmospheric physics and works towards the dynamical core of OpenIFS and incremental 4D-Var data assimilation.

**Status:** early development. The first topic is a single column of air: pressure and geopotential from surface pressure and layer temperatures. The library derives the discrete formulas of OpenIFS from hydrostatic balance and the gas law, and proves their ordering, their error in an isothermal atmosphere, and three exact identities. Two unmodified OpenIFS routines agree with these formulas up to rounding on 64 synthetic cases ([results](compare/results.md)). A second discretisation, with temperature linear in pressure within each layer, keeps the column energy identity and is exact where the OpenIFS scheme is not; this is a result about one column, not about a forecast model. See [the design](docs/design.md) for the scope, and for what is not claimed.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), then run:

```
lake exe cache get
./check.sh
```

To repeat the comparison with OpenIFS, which also needs `gfortran`, `python3` and `curl`:

```
compare/run.sh WORK_DIR
```

## Name

In 1904 Vilhelm Bjerknes argued that a forecast needs two things: the present state of the atmosphere and the laws by which it changes. Today these are data assimilation and the forecast model. Jacob Bjerknes later linked El Niño to the tropical circulation and to mid-latitude weather.

This is an independent project. It is not affiliated with the Bjerknes Centre for Climate Research in Bergen, ECMWF or JCSDA.

## License

Apache-2.0. See [LICENSE](LICENSE).

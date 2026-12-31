# Bjerknes

A Lean 4 library of meteorology. It starts from basic atmospheric physics and works towards the dynamical core of OpenIFS and incremental 4D-Var data assimilation.

**Status:** design stage. There are no proofs here yet. The first version covers a single column of air: pressure and geopotential from surface pressure and layer temperatures, compared with two OpenIFS routines. See [the design](docs/design.md).

## Name

In 1904 Vilhelm Bjerknes argued that a forecast needs two things: the present state of the atmosphere and the laws by which it changes. Today these are data assimilation and the forecast model. Jacob Bjerknes later linked El Niño to the tropical circulation and to mid-latitude weather.

This is an independent project. It is not affiliated with the Bjerknes Centre for Climate Research in Bergen, ECMWF or JCSDA.

## License

Apache-2.0. See [LICENSE](LICENSE).

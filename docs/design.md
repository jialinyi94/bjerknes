# Bjerknes: design

Bjerknes is a Lean 4 library of meteorology. It starts from basic atmospheric physics and works towards two targets: the dynamical core of ECMWF's OpenIFS, and incremental 4D-Var data assimilation. The code is Apache-2.0. It is an independent project, not affiliated with ECMWF, JCSDA or the Bjerknes Centre for Climate Research in Bergen.

## 1. Scope

The work has three layers:

1. **Equations.** What a model solves and what those equations conserve.
2. **Algorithms.** The discrete formulas: what they still conserve, whether each step has a solution, how large the error is. This layer matters most.
3. **Programs.** Whether selected Fortran routines compute the discrete formulas. Only a few key routines, compared numerically, not verified as programs.

We do not claim that a forecast is accurate, that an empirical cloud or convection formula is right, that 4D-Var finds a global minimum, or that an analysis is the best possible one. For empirical formulas we prove only properties such as water conservation and non-negativity.

### Roadmap

| Step | Content |
|---|---|
| 1 | Dry thermodynamics, hydrostatic balance, potential temperature, geostrophic balance, potential vorticity |
| 2 | Shallow water on the sphere, quasi-geostrophic equations, hydrostatic primitive equations |
| 2, tropics | Delayed-oscillator model of ENSO, Matsuno waves, Gill response, Rossby waves into mid-latitudes |
| 3 | OpenIFS dynamical core: spectral transform, vertical levels, semi-implicit and semi-Lagrangian steps |
| 4 | Selected physics, starting with the cloud scheme |
| 5, alongside 2 and 3 | Incremental 4D-Var (section 7) |

Steps 3 and 4 are worked out in the [map of OpenIFS](openifs-map.md).

The first tropical target is a full proof of when the delayed oscillator oscillates without forcing. It comes after the dynamical core of OpenIFS.

## 2. Version 1: one column of air

Given surface pressure and the temperature of each layer, compute the pressure and geopotential of each level. The references are two routines in `ecmwf-ifs/openifs`, branch `openifs-lts/CY48R1.1`, commit `91bac08fda7c75d984332f480a5f3babf5d47299`, under `ifs-source/arpifs/adiab/`:

- `gphpre.F90` computes pressures, and also `delta`, `alpha` and `rtgr`. It absorbed the older `GPXYB`, which no longer has its own file.
- `gpgeo.F90` computes geopotential from temperature, `delta` and `alpha`.

We cover the finite-difference branch with the logarithmic `delta`: `LVERTFE=.FALSE.`, `NDLNPR=0`. **This is not the default for ECMWF's hydrostatic model**, which sets `LVERTFE=.TRUE.` (finite elements, `yomcver.F90`). Finite elements belong to step 3.

### Formulas

Half levels run from 0 (top) to L (surface); layer k lies between half levels k-1 and k. Write p⁻ = p[k-1], p⁺ = p[k], Δp = p⁺ - p⁻. At the surface A[L] = 0 and B[L] = 1, so p[L] = pₛ.

| Quantity | Formula |
|---|---|
| Half-level pressure | p[k] = A[k] + B[k] pₛ |
| `delta` | δ[k] = ln(p⁺/p⁻) |
| `alpha` | α[k] = 1 - (p⁻/Δp) δ[k] |
| Half-level geopotential | φ½[k-1] = φ½[k] + R T[k] δ[k], with φ½[L] = φₛ |
| Layer geopotential | φ[k] = φ½[k] + α[k] R T[k] |
| Layer pressure | (p⁻ + p⁺)/2 if `LAPRXPK`, otherwise exp(-α[k]) p⁺ |

**The top layer is special.** If p[0] ≤ `TOPPRES` (0.1 Pa), the code uses δ[1] = ln(p[1]/`TOPPRES`) and α[1] = `RHYDR0`. The default `RHYDR0` is ln 2 when `LECMWF` is true and 1 otherwise. The definitions take α[1] as a parameter so that both choices can be studied.

Fortran makes this choice once per call: if any column in the batch has p[0] ≤ `TOPPRES`, every column gets the special top layer. We assume B[0] = 0. Then p[0] = A[0] is the same for all columns, and the choice cannot differ between them.

## 3. Conventions

- **Units.** SI, as plain real numbers: Pa, K, m, J kg⁻¹. Units are stated in docstrings, not in types.
- **Directions.** Height increases upwards. Pressure and level index increase downwards, as in OpenIFS.
- **Height.** The main variable is geopotential φ = g z, with constant g. Height is φ/g.
- **Indexing in Lean.** Layers are 0-based: layer `i` lies between half levels `i` and `i+1`, and is `JLEV = i+1` in Fortran. Half-level indices agree. The conversion is written once, next to the definitions.
- **Constants.** R and g are positive parameters in theorems. Numerical values, taken from `yomcst.F90`, appear only in examples and in the comparison.
- **Assumptions.** Positivity and ordering of pressure are explicit hypotheses. No definition relies silently on `log 0 = 0` or division by zero.

## 4. Theorems for version 1

**Continuous column**

- **C1, hypsometric equation.** From dp/dz = -ρg and p = ρRT, the geopotential difference between two levels is the integral of RT/p over pressure.
- **C2, isothermal column.** With constant T, p(z) = p(0) exp(-gz/(RT)).

**From continuous to discrete**

- **D1, where δ and α come from.** If T is constant within a layer, R T δ is exactly the geopotential thickness of the layer, and R T α is exactly the mass-weighted mean of φ over the layer minus φ at its base.

**Properties of the discrete column**

- **D2, ordering.** If p[k] increases with k and T > 0, then φ½[k] < φ[k] < φ½[k-1]. The top layer needs its own condition, α[1] < δ[1].
- **D3, isothermal error.** Half-level values are exact below the special top layer. With `LAPRXPK` true, the layer value differs from the exact φ at the layer pressure by an amount between 0 and (1 - ln 2) R T (Δp/p⁺)². In a top layer with p[0] = 0, the error is zero for α[1] = ln 2 and (1 - ln 2) R T for α[1] = 1. With `LAPRXPK` false, the layer pressure is exp(-α) p⁺ and the isothermal layer error is exactly zero.
- **D4, energy conversion.** For any numbers D[k], and for any α and δ,
  Σ φ[k] D[k] = φₛ Σ D[k] + Σ R T[k] (δ[k] Σ_{j<k} D[j] + α[k] D[k]).
  With D[k] the mass divergence of layer k, the right-hand bracket is the one used for vertical motion in `gpcty.F90`. This is the single-column part of energy conservation, and it holds for either value of `RHYDR0`.
- **D5, pressure gradient.** The coefficient `rtgr` satisfies rtgr[k] Δp[k] = δ[k] B[k-1] + α[k] ΔB[k]. With D4 and B[0] = 0 this gives Σ φ[k] ΔB[k] = φₛ + Σ R T[k] rtgr[k] Δp[k], the single-column part of the angular-momentum argument. In the special top layer it needs B[0] = 0 and (1 - α[1]) B[1] = 0.
- **D6, column energy identity.** If p[0] = 0, then
  Σ φ[k] Δp[k] = φₛ pₛ + Σ R T[k] Δp[k] - (1 - α[1]) R T[1] p[1].
  The continuous identity has no last term, so the discrete one matches it exactly when α[1] = 1. A second form covers p[0] > `TOPPRES`, with the term φ½[0] p[0] on the left and no defect.

D3 and D6 together describe a real trade-off. With mean layer pressure, α[1] = ln 2 is exact for an isothermal top layer but leaves a defect in D6; α[1] = 1 does the reverse. D4 shows that this defect is not a failure of the model's energy conservation. The documentation must say so wherever D6 appears.

D3 to D6 were checked numerically before being listed here, D4 to D6 on columns of 10, 60 and 137 layers. That is evidence, not proof.

### Last item: a different discretisation

Replace constant T in each layer by T linear in pressure, keeping the layer mean T[k] and taking the slope from neighbouring layers. Define φ[k] as the mass-weighted mean of φ over the layer. Assume p[0] > 0 and at least two layers. Proved in `LinearLayer.lean`:

- **N1.** The column energy identity (second form of D6) still holds exactly.
- **N2.** If T is linear in pressure, the new half-level values are exact, while the old ones have a non-zero error whenever the slope is non-zero.

In a numerical trial with T proportional to p^0.19, the largest half-level error fell from 2273 to 727 J kg⁻¹ with 40 layers, and from 590 to 84 with 80. N1 and N2 do not show that the new scheme is better inside a full model: φ then depends on neighbouring layers, so vertical motion and the pressure gradient would need matching changes. N3 works out the first of these; the second is open.

- **N3, matching vertical motion.** In both schemes φ is linear in temperature, φ = φₛ + G T. Hence Σ φ[k] D[k] = φₛ Σ D[k] + Σ T[k] (Gᵀ D)[k], and D4 is the case where G comes from δ and α. The theorem writes out Gᵀ D for the new scheme: the term OpenIFS uses, plus slope terms from neighbouring layers.

## 5. Comparison with Fortran

1. **Fortran side.** A script downloads the needed files at the pinned commit, checks their SHA-256, and compiles the unmodified `gphpre.F90` and `gpgeo.F90` with `gfortran`, our own driver, and small stand-ins for infrastructure such as tracing. No OpenIFS source is stored in this repository.
2. **Lean side.** Real logarithms cannot be executed, so Lean computes rational lower and upper bounds, with a proof that the real-valued definition lies between them. This needs no floating-point library.
3. **Comparison.** Inputs and Fortran outputs are exchanged as exact binary values. The report gives, for each quantity, the largest distance from the Lean interval, in absolute and relative terms.

Cases: 10, 60 and 137 layers; p[0] = 0 and p[0] > `TOPPRES`; isothermal and varying temperature; both values of `LAPRXPK` and `RHYDR0`; several columns in one call, with B[0] = 0. Level coefficients are synthetic, not ECMWF's operational tables.

The comparison runs on GitHub Actions, whose Ubuntu images include `gfortran`. The same script works on any machine that has the compiler.

Agreement on these cases is a test, not a proof about the Fortran program. Tolerances will be set per quantity from a rounding estimate, before looking at the results: α is computed by subtraction, so thin layers lose digits.

## 6. Dependencies and layout

**Mathlib is the only dependency**, pinned to v4.37.1 with the matching Lean release.

- Physlib uses the same Lean version, so it can be added later. Its fluid dynamics is not needed for one column.
- PaperLib has primitive equations, but warns that its definitions may be mistranslated. We may read it and would check any definition before borrowing it.
- FloatLib and FloatSpec are not needed, because section 5 uses rational bounds.

```
Bjerknes/Column/Continuous.lean      C1, C2
Bjerknes/Column/Defs.lean            discrete definitions, index conversion
Bjerknes/Column/Derivation.lean      D1
Bjerknes/Column/Order.lean           D2
Bjerknes/Column/Isothermal.lean      D3
Bjerknes/Column/Conservation.lean    D4, D5, D6
Bjerknes/Column/LinearLayer.lean     N1, N2, N3
Bjerknes/Column/Enclosure.lean       executable bounds for the discrete column
Bjerknes/Numeric/Bounds.lean         rational intervals
Bjerknes/Numeric/LogBounds.lean      rational bounds for the logarithm
BjerknesTest/                        one example file per topic, axiom audit
compare/                             Fortran driver, stand-ins, scripts, results
check.sh                             checks every proof
```

Examples do not import each other. Each main theorem has an example with concrete numbers that meets all its hypotheses.

## 7. Room for data assimilation

The method is incremental 4D-Var; the reference code is `src/oops/assimilation` in `JCSDA/oops`. Order of work:

1. Linear Gaussian case. For observations at one time, 3D-Var and the Kalman filter give the same analysis. Over a window, the 4D-Var trajectory **at the end of the window** equals the Kalman filter analysis there. Conditions: the same prior mean and covariance at the start, a linear model without model error, linear observation operators, observation errors independent between times, and invertible covariances.
2. Tangent-linear and adjoint models for Lorenz-95.
3. Incremental 4D-Var for Lorenz-95, with convergence of the inner solver to the minimum of the inner quadratic problem.
4. The same for the quasi-geostrophic model.
5. Weak-constraint 4D-Var. Ensemble Kalman filters may follow.
6. Later, the OpenIFS dynamical core.

As in OOPS, assimilation is separate from the model, so 4D-Var is proved once. A forecast model will be a plain step function `State → State`; its tangent-linear model is the Fréchet derivative and its adjoint is the Hilbert-space adjoint, both already in Mathlib. Version 1 has no time step, so it defines no model interface.

## 8. When version 1 is done

- `./check.sh` checks every proof. There is no `sorry`, and an audit confirms that the main theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- C1 to D6 are proved, each with a satisfiable example. N1 and N2 are proved, or the attempt is written up.
- One further command repeats the Fortran comparison, and the measured differences are recorded.
- CI runs both on every pull request, with read-only permissions and actions pinned to commits.

Each pull request does one thing and gets one independent review, which asks whether the definitions are right, whether any theorem is empty, and whether the hypotheses can hold together.

## 9. Early trials

Two questions could have changed the plan, so they were tried first. Neither did.

1. **Logarithm bounds.** With 128-bit rounding and 42 series terms, the bounds are about 2^-122 apart or closer for ratios up to 10^5. Computing 411 of them, enough for three columns of 137 layers, takes about 0.25 seconds in the Lean interpreter.
2. **Compiling the Fortran files.** Both routines compile unmodified, together with four original OpenIFS modules and small stand-ins. All 64 cases run.

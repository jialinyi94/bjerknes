# Map of OpenIFS

This page says what "all of OpenIFS" means for this project, which routines that covers, what we want to prove about them, and in which order. It is a plan. Nothing here is a result unless it says so.

Source: `ecmwf-ifs/openifs`, branch `openifs-lts/CY48R1.1`, commit `91bac08fda7c75d984332f480a5f3babf5d47299`. The full list, one line per routine, is in [openifs-routines.tsv](openifs-routines.tsv).

## 1. What "all of OpenIFS" means

**All computation that advances the forecast by one time step with the default settings, plus the wave model, plus the setup routines that build the matrices and weights used by that computation.**

- **Default settings** are the code's defaults with `LECMWF=.TRUE.`, combined with the repository's own forecast test `ifs-test/tests/t21/test_fc`. Some defaults depend on resolution, so a concrete case is needed.
- **Setup is included where it builds numerical operators**: finite-element matrices, Gaussian latitudes and Legendre functions, the semi-implicit matrix, diffusion coefficients, interpolation tables. Most properties of the dynamics are properties of these. Reading settings and initial fields is excluded.
- **Excluded:** file input and output, parallel communication, memory handling, diagnostics that do not feed back into the forecast, general linear algebra libraries, and control routines that mainly call others. Control routines contain some arithmetic of their own. It is covered together with the routines they call.

Three limits of this definition:

- **The wave model is the one exception to the defaults.** It is off by default (`LWCOU=.FALSE.`, `su0phy.F90`) and the test does not switch it on, but ECMWF's operational forecasts use it. We include it as if it were on, in both directions: `LWCOU=.TRUE.` alone only sends the wind to the waves, and `LWCOU2W=.TRUE.` is needed for the waves to change the surface roughness. The wave model also needs a settings file that OpenIFS does not ship. We take the settings that ECMWF publishes with the separate wave code (`ecmwf-ifs/ecwam`, `ecwam_run_model.sh` and its O48 test): `IPHYS=1`, `IPROPAGS=2`, `ISNONLIN=0`, `LLGCBZ0=T`.
- **The dynamical core is checked against a run; the physics and the waves are not.** The list comes from a script that followed the calls in the source from `STEPO`, with unclear conditions settled by hand. We then compared it with the routines that the dry step of section 4 calls, as counted by the model's own profiler. That added five routines we had missed and removed two that are not called. Most routines of the spectral transform are invisible to the profiler, so for those the run shows only that the two routines that call them (`LTINV`, `LTDIR`) ran. Physics and waves were off, so their lists may still contain mistakes of the same kind.
- **Small inline functions are not counted**, for example the saturation vapour pressure formulas. They are defined along with their block.

## 2. What the default step reaches

| Block | Routines in the step | Lines | Setup routines | Lines |
|---|---:|---:|---:|---:|
| Vertical: finite elements, pressure, vertical motion, pressure gradient | 13 | 3,024 | 11 | 3,119 |
| Spectral transform | 23 | 3,059 | 8 | 2,393 |
| Semi-implicit solve | 8 | 1,634 | 2 | 381 |
| Semi-Lagrangian advection | 24 | 11,707 | 3 | 1,029 |
| Mass correction after advection | 4 | 1,065 | | |
| Horizontal diffusion, filter, friction near the top | 3 | 1,303 | 4 | 1,303 |
| **Dynamical core** | **75** | **21,792** | **28** | **8,225** |
| Coupling of physics to dynamics | 6 | 855 | | |
| Radiation | 91 | 20,147 | | |
| Turbulence | 9 | 4,488 | | |
| Gravity-wave drag | 4 | 1,697 | | |
| Convection | 15 | 6,866 | | |
| Cloud | 7 | 6,072 | | |
| Land, snow, lakes, sea ice, ocean surface | 38 | 15,492 | | |
| **Physics** | **170** | **55,617** | | |
| **Waves** | **29** | **5,207** | **15** | **3,072** |
| **Total** | **274** | **82,616** | **43** | **11,297** |

Line counts include comments and declarations. Another 56 control routines (22,237 lines) are reached but not counted; this does not include those of the wave model.

**Version 1 is not on this path.** It covers the finite-difference branch of `GPHPRE` and `GPGEO`. The default is finite elements (`LVERTFE=.TRUE.`, with the newer spline operators, `LVFE_ECMWF=.FALSE.`), where even the layer quantity `delta` has a different formula: Δp/p at the full level instead of a logarithm. Version 1's definitions and continuous theorems can be reused; its discrete theorems do not carry over automatically.

**Options not reached, and not planned:** non-hydrostatic dynamics, Eulerian advection, predictor-corrector steps, stretched grids and limited-area versions, fast Legendre transforms (only above wavenumber 1280), atmospheric chemistry and prognostic aerosol, stochastic physics, the ocean model, urban surfaces, the older and simplified physics schemes, and other radiation solvers.

**Mass corrections are on by default.** Advection does not conserve mass, so the code corrects the totals after it, as the documentation describes (Part III, 3.2.6). `LTRCMFBC` and `LTRCMFIX_PS` are true (`sugfl1.F90`), and with `LECMWF=.TRUE.` the correction applies to water vapour, cloud water, cloud ice, rain and snow (`sudefo_gflattr.F90`). Surface pressure is corrected in the same call. A comment in `pfixer.F90` says this depends on `LGPMASCOR`, which is off, but the code does not test it. An older, separate correction of the total mass of air (`LMASCOR`, `LGPMASCOR`) is off.

## 3. Block by block

"Targets" are statements we intend to prove or refute. For every block, the first step is to write the default branch as Lean definitions.

### Vertical

- **Targets.** **Proved:** projecting the integral of the fitted spline onto the output splines returns that integral on the whole column exactly when the fitted spline is constant (`Bjerknes/Column/OperatorExactness.lean`). The output splines are only cubic, which leaves quadratics; the zero slope that the fit assumes at the top and at the surface (Part III, 2.2.2) leaves constants. This holds for any spline spaces with the properties of the OpenIFS construction. The Lean definition of the operator has them for any number of layers. At single levels the result may still be exact, and this says nothing about the size of the error. **Proved:** the two layer coefficients integrate to exactly 0 and 1 after setup rescales them (eq. 2.28; `SUVFE_ADJUST_AB`, `Bjerknes/Column/LayerCoefficients.lean`), so the layer thicknesses integrate to the surface pressure. For `GPCTY`: the pressure at every level changes by what flows in from the sides and through the level, nothing flows through the surface, and `VVEL` is the rate of change of pressure following the air (`Bjerknes/Column/Continuity.lean`). All of this holds for any integral matrix for which the two divisors in the rescaling are not zero. The surface pressure tendency is the integrated mass divergence by definition. `GPGRXYB` and `GPGRGEO` return the exact derivatives of `LNPR` and of the discrete geopotential, and `GPGRP` adds `R T` times the exact derivative of the logarithm of level pressure, again for any matrix (`Bjerknes/Column/PressureGradient.lean`). The two terms need not cancel for air at rest over a slope. By default the caller then corrects the result with the spectral filter of the previous step (`LGRADSP`); that arithmetic will be covered with `SPFILT`. `GP_SPV`, `GPRCP`, `CTVTOT` and `GPRT`: surface pressure is positive, and so are the gas constant and the heat capacity of moist air when no mass fraction is negative and some dry air is left. The gradients of surface pressure and of `R T` are exact. With virtual temperature as the spectral variable the second needs no gradient of moisture (`Bjerknes/Column/MoistAir.lean`). `GP_TNDLAGADIAB_UV`: the Coriolis force does no work and the friction near the top, which is off by default, never adds kinetic energy (`Bjerknes/Column/WindTendency.lean`). **Refuted in general:** that full-level pressure (`GPHPRE`) lies inside its layer. With two layers of positive thickness the two level pressures are still ordered, but the upper one can be negative and the lower one can exceed surface pressure. `Bjerknes/Column/LevelPressure.lean` has the exact conditions and level coefficients for both cases. With three layers even the order can fail (computed, not proved). **Proved for any number of layers:** pressure at a level is the sum of the layers above, half of its own layer, and a defect that depends only on how `dp/dη` in the other layers differs from its own. If pressure at the two sides is taken as the sum of the thicknesses above, the level lies inside its layer exactly when the absolute value of the defect is smaller than half the layer. The half-level pressures of the program differ from these sums, because they are not rescaled; a sufficient condition on the thicknesses allows for that. A level that lies inside its layer at two surface pressures does so at all between them (same file). On six sets of levels, including the code's own 19 and 31, the sufficient condition holds at 500 and 1100 hPa, so every level pressure lies inside its layer for all surface pressures between them (computed, [results](../vertical/results.md)). **Still open,** as a property of the matrix, so it counts for `VERDISINT`: bound the energy error described next at realistic resolution.
- **Answered: the energy identities do not hold in general with finite elements.** Sums over layers become a matrix that integrates over the vertical coordinate. The geopotential part of the work done by the pressure gradient then equals the matching term of the temperature equation, for every temperature and divergence, **if and only if** the matrix satisfies a discrete integration by parts (`energy_conversion_iff`). Version 1 is exact for a related reason: its sums above and below a layer are adjoint (`layerBelow_adjoint`). The OpenIFS construction fails the condition in its smallest case: we derive its matrix for two layers and show that both this identity and the one for stored energy fail there (`Bjerknes/Column/TwoLevels.lean`). For any matrix, `energy_conversion_error` gives the exact remainder. The stored-energy identity already fails in version 1 when the pressure at the top is zero and `RHYDR0 = LOG(2)`, as at ECMWF; the energy conversion is what finite elements lose. Computed, not proved: with the code's own 19 and 31 levels the error is 0.3 % for uniform divergence. For any profile whose divergence is nowhere larger in absolute value, it is at most 0.6 % of the conversion for uniform divergence. It does not shrink from 19 to 31 levels; on smooth synthetic levels it does shrink with many layers ([results](../vertical/results.md)).
  - *What this does not say.* It concerns the vertical scheme in one column. It is not a statement about forecast quality, and finite elements were chosen for accuracy.
  - *What was known.* The finite-difference scheme was designed to conserve energy (Simmons and Burridge 1981; Part III, 2.2.1). Section 2.2.2 makes no such claim for finite elements. That the dynamics of the IFS do not conserve energy is known. [Rackow et al. (2025)](https://doi.org/10.5194/gmd-18-33-2025) measured the energy imbalance of the whole atmosphere model. They attribute most of it to water, and relate the remainder, below 1 W/m², to the non-conserving dynamics and the mass fixers. Integration by parts is also behind a related condition on the vertical operators of the non-hydrostatic model ("C1"), which finite-element operators do not satisfy without a special construction ([Subías 2016](https://arxiv.org/abs/1601.03446)). We did not find the condition above, or the failure of these identities, stated for the hydrostatic finite-element scheme. We could not read Untch and Hortal (2004), the comment on it by Staniforth and Wood (2005), or Vivoda et al. (2018), so they may say it.
  - *To try later.* Is there an integral matrix that satisfies the condition and is at least as accurate as the present one?
- **Comparison.** Most routines take plain arrays and small derived types, so they can be compiled alone. **Done for the routines that use the matrix:** `GPHPRE`, `GPGEO`, `VERDISINT`, `VERINT` and `SUVFE_ADJUST_AB` agree with the Lean definitions within a rounding estimate. **Done for the setup:** the matrix, the rescaled coefficients, full-level pressure and geopotential agree with an independent high-precision reconstruction to 2e-14 ([results](../vertical/results.md)). The same operator is defined in Lean for any number of layers, but it has been evaluated there only for two, so the routines that build it do not count as matched.
- **Hardest. Done.** The program builds its matrix by inverting a fit matrix and a mass matrix in floating point. Both are invertible in exact arithmetic, for two or more layers and any increasing full levels, in every basis of the spline spaces. The default levels are increasing. So the matrix fits, integrates, projects and evaluates, and it is exact for constant data (`Bjerknes/Column/LayerOperator.lean`, `SplineFit.lean`, `SplineOperator.lean`). The Lean definition uses powers and truncated powers, and every basis of the same spaces gives the same matrix. The B-splines of the program, on the knots that its formula gives, are such a basis (`Bjerknes/Column/BSpline.lean`). So in exact arithmetic the program builds this matrix. This says nothing about rounding in the inversion.

### Spectral transform

- **Targets.** Going to grid points and back returns the same coefficients, in exact arithmetic. This rests on the orthogonality of the Legendre functions and on Gaussian quadrature being exact for the degrees that occur. Going from wind to vorticity and divergence and back is the identity for winds within the truncation. The transform preserves the quadratic norm. **Proved:** the functions of one order are orthonormal, and multiplication by the sine of latitude and the derivative couple only neighbouring degrees (`Bjerknes/Spectral/Legendre.lean`). `SUPOLF` computes these functions in each of its three branches (`Bjerknes/Spectral/LegendreProgram.lean`, which also says what is left out). There is exactly one set of Gaussian latitudes for each number of rows `N`, and the weighted sum over them is exact for polynomials of degree below `2 N`. So the functions of one order are also orthonormal on the grid if the sum of their degrees is below `2 N` (`Bjerknes/Spectral/GaussianLatitudes.lean`). The cosine series with which `CPLEDN` evaluates the Legendre polynomial is that polynomial, a Newton step is possible and changes nothing exactly at the Gaussian latitudes, and its weight is the right one (`Bjerknes/Spectral/CosineSeries.lean`). For one zonal wavenumber, `LEINV` and `ASRE1B` followed by `PRFI2B` and `LEDIR` return the same coefficients if the wavenumber is kept on all rows and there are more rows than the truncation; then the squared norm is also the same. **Refuted for reduced grids:** if a wavenumber is left out on some rows near the poles, some field does not come back (`Bjerknes/Spectral/LegendreTransform.lean`). How large that error is we have not studied. **Still open:** the convergence of the Newton iteration (`SUGAW`, `GAWL`), the Fourier part, the wind, and both targets for a whole field.
- **Comparison.** The transform library also exists as a separate public code (`ecmwf-ifs/ectrans`). Compare one wavenumber at a time, then a whole field at T21.
- **Hardest.** A text search of Mathlib found Legendre polynomials only in shifted form. Mathlib has Gaussian quadrature for the Chebyshev weight, but not for the Legendre case. Associated Legendre functions and their quadrature are built here from the recurrence.

### Semi-implicit solve

- **Targets.** The linear system has exactly one solution when the vertical matrix has positive eigenvalues, and the computed fields then satisfy the implicit equations. This includes the implicit Coriolis terms, which are on by default and couple neighbouring wavenumbers. For the linearised equations, find when the step is stable. **Proved:** in the weights of the vertical integral, the vertical matrix is a sum of squares plus what the energy conversion of the column leaves over. So with a discrete integration by parts it is symmetric and has no negative part. Whenever every layer has a positive weight and the weighted form is not negative, symmetric or not, the system has exactly one solution (`Bjerknes/Dynamics/SemiImplicitMatrix.lean`). This stays true with the implicit Coriolis terms, for every time step, and the solution then has no more wind energy than the right-hand side: the Coriolis coupling is symmetric in the weights of kinetic energy and enters the equations for vorticity and divergence with opposite signs (`Bjerknes/Dynamics/ImplicitCoriolis.lean`). The right-hand side includes a pressure gradient, so this is not yet a statement about a whole step. Removing the vorticity first, as the program does, is correct. The pentadiagonal solver is correct for every eigenvalue that is not negative: no pivot is zero (`Bjerknes/Dynamics/Pentadiagonal.lean`). So if the vertical matrix has a full set of real eigenvectors, every layer has a positive weight and the weighted form is not negative, then the result of the solve (`SPCIMPFINIT`, `SPCSI`, `SPCIMPFPOST`) satisfies the implicit equations for vorticity, divergence, temperature and surface pressure, for every wavenumber except the global mean (`Bjerknes/Dynamics/SpectralSolve.lean`). No eigenvalue is negative under these conditions. For the linear terms of the scheme alone (`SITNU`, `SIGAM` and Coriolis), a whole step keeps an energy exactly for every real eigenvector of the vertical matrix. So if the eigenvalue is positive, the wind of that mode stays bounded for any time step (`Bjerknes/Dynamics/LinearStep.lean`). Open: that the matrix has a full set of real eigenvectors, and for which temperatures other than the reference the step is stable.
- **Comparison.** **Done:** `SITNU`, `SIGAM` and `SUBMAT` alone ([results](../vertical/results.md)), and `SPCIMPFINIT`, `SPCIMPFSOLVE` with `SIMPLICO`, and `SPCIMPFPOST` for given eigenvalues ([results](../solver/results.md)). Next the full solve (`SPCSI`) for one zonal wavenumber, together with the dry step.
- **Hardest.** Positive eigenvalues are not obvious for the finite-element matrix, which is not symmetric in these weights. We may only be able to certify them for given sets of levels. A unique solution does not need them: it is enough that the weighted form is not negative. That is proved for one case of two layers, and computed, not proved, for six sets of levels ([results](../vertical/results.md)). But the program solves each vertical mode on its own, and for that `SUSI` needs real eigenvalues.

### Semi-Lagrangian advection

- **Targets.** Interpolation weights sum to one and reproduce cubic polynomials. With the limiter, no new maximum or minimum appears, so non-negative water stays non-negative. The departure point is found in Cartesian coordinates by a fixed number of iterations, starting from the result of the previous step (Part III, 3.2.3). The iteration converges when the time step times the wind gradient is small enough; bound the remaining error, and the effect of moving the point back onto the sphere. In the stratosphere the vertical part switches smoothly between a first-order and a second-order formula (3.2.4); show that the result always lies between the two. The vertical filter on temperature (3.2.5) keeps constants and creates no new extremes before interpolation. Advection does **not** conserve mass exactly (3.2.6); show this with an example. The next block corrects the totals.
- **Comparison.** The weight and interpolation routines take plain arrays and can be tested alone. The trajectory needs more of the model's data types.
- **Hardest.** Departure points on the sphere, and the largest routines of the dynamical core (`LARCINB`, `LAPINEB`, `LASCAW`).

### Mass correction

- **Targets.** After `PFIXER` the global mean of surface pressure equals the mean before the step, exactly in real arithmetic, and pressure stays positive. `QMFIXER` adds a correction to each water field, larger where interpolation is less certain. Without its limiter the global total is restored exactly, provided at least one weight is non-zero; the limiter keeps values within the range around the departure point and can break this. Prove the first, give an example of the second, and bound what is lost. The documentation then lists a final rescaling that restores the total again (3.2.6, step 6); in the code it is off by default (`LTRCMFQM=.FALSE.`), and turning it on can push values slightly outside the range. The correction of surface pressure is applied at grid points; find out whether the spectral transform that follows keeps it.
- **Comparison.** `PFIXER` and `QMFIXER` need the grid and its parallel sum. `GPPWC` and `LAMINMAXINT` take plain arrays.
- **Hardest.** Nothing deep.

### Horizontal diffusion, filter and friction

- **Targets.** **Proved** (`Bjerknes/Dynamics/Diffusion.lean`): every wave is multiplied by a factor between 0 and 1, and shorter waves are never damped less. The coefficients are not negative and are zero for the global mean. Temperature is different: the program damps `T - c ln(ps)`, so `T` alone can grow. Below the tropopause `c` is the derivative of a reference temperature in the logarithm of surface pressure at a fixed model level. The reference has a constant lapse rate. The filter acts only on the vorticity of the pressure gradient. Its factors lie between 0 and 1 too, but it is strongest at about 0.84 of the truncation, not at the smallest wave. The spectral diffusion, including the extra damping near the top, leaves the zonal mean alone (Part III, 2.2.11; the code agrees, `LM0DAMP=.FALSE.`). With 91 levels or fewer a separate friction does slow the zonal mean of the eastward wind, but only if the model top lies above 9.9 hPa. With the 19 levels of our dry step it is off, so `FSPGLH` does not run there.
- **Comparison.** `SPFILT`, `FSPGLH` and the unstretched branch of `SPCHOR`, on random coefficients.
- **Hardest.** Nothing deep; the setup of the coefficients has many special cases.

### Physics

For empirical formulas we give definitions and prove conservation, non-negativity and solvability. **We never claim that an empirical formula is right.**

| Block | Targets | Comparison | Hardest |
|---|---|---|---|
| Coupling | Adding up tendencies loses nothing; what averaging along the trajectory conserves | Routine by routine | Saying precisely which column budget is meant |
| Radiation | Heating equals the net flux difference; fluxes non-negative; layer reflection and transmission within [0, 1] | The solver exists as a separate public code (`ecmwf-ifs/ecrad`); the gas tables are read from ECMWF data files | Random cloud columns; 30 routines of fitted gas absorption |
| Turbulence | The implicit solve has one solution; heat, moisture and momentum change only through the surface | Solvers alone, then `VDFMAIN` | Coupled solve with the surface tiles |
| Gravity-wave drag | Momentum change equals the stress difference; wind energy does not grow | Routine by routine | Limits applied after the formulas |
| Convection | Column water and moist static energy are conserved; fluxes stay within their limits | `CUMASTRN` with synthetic columns | Iterations and many branches |
| Cloud | Total water and energy conserved; no negative water; the implicit solve has one solution | `CLOUDSC` exists as a separate public program (`ecmwf-ifs/dwarf-p-cloudsc`) | One routine of 4,303 lines |
| Surface | Water and energy budgets of soil, snow and lakes close; tile fractions sum to one | One component at a time | Many small schemes with their own corrections |

### Waves

The wave model carries an energy spectrum over frequency and direction at every sea point. It moves the energy along, then adds sources and sinks.

- **Targets.** Advection: when the time step is small enough, all weights are non-negative, so the spectrum stays non-negative; find what total the scheme conserves. Sources: after the implicit step and its limiters, the spectrum lies between its floor and its ceiling for any input. The four-wave interaction should conserve energy, momentum and wave action before discretisation; find out which of these survive in the discrete version. The iteration for the wave number converges to the unique root of the dispersion relation. Input, whitecapping and bottom friction are empirical: we define them and prove signs only.
- **Comparison.** The wave code exists as a separate public program (`ecmwf-ifs/ecwam`) with reference results, but its version may differ from the one in OpenIFS. Most source terms take plain arrays and can be tested one at a time. The program can also set up a planet without land, which avoids depth data.
- **Hardest.** The surface stress iteration (`TAUT_Z0`), where wind, roughness and waves depend on each other; whether it converges is not obvious.

## 4. Order

1. **Check the end point first. Done.** OpenIFS builds in the public workflow (10 to 15 minutes) and runs one dry step of 3600 s at T21 with 19 levels, without any ECMWF data: [`step/`](../step). The start is a baroclinic wave that the code makes from formulas (`N3DINI=2`, `NTESTCASE=41`). The model's restart file gives the state after the step in full precision, which is what step 6 needs on the OpenIFS side. Physics, radiation and waves are off, so this says nothing about what those blocks need.
2. **Vertical** (24 routines with setup). It is closest to version 1, and the semi-implicit solve needs it.
3. **Semi-implicit solve** (10) **and diffusion** (7). Both are linear algebra once the spectral coefficients are given.
4. **Spectral transform** (31). Mostly separate mathematics, so it can move earlier.
5. **Semi-Lagrangian advection** (27) **and mass correction** (4). The largest block, with the fewest conservation properties.
6. **One dry step.** All of the above composed in Lean, and compared with one step of OpenIFS on the same input.
7. **Physics**, starting with coupling and cloud, then turbulence, convection, surface, gravity-wave drag and radiation.
8. **Waves.** They meet the rest of the model only at the ocean surface and in turbulence, so they come after those blocks.

The end point in step 6 has a known difficulty. Version 1 compares with intervals proved in Lean. That may be too slow for a whole step, even at T21. We may have to use an ordinary floating-point version of the definitions there, which is weaker evidence, and we would say so.

## 5. Progress

| | Routines | Defined | Properties proved | Matched with Fortran |
|---|---:|---:|---:|---:|
| Step, dynamical core | 75 | 29 | 24 | 10 |
| Setup operators | 28 | 15 | 14 | 2 |
| Step, physics | 170 | 0 | 0 | 0 |
| Waves, step | 29 | 0 | 0 | 0 |
| Waves, setup | 15 | 0 | 0 | 0 |

- **Defined:** the default branch is written in Lean.
- **Properties proved:** the targets of section 3 that concern this routine are proved or refuted.
- **Matched:** the unmodified Fortran routine agrees with the definition within a stated rounding estimate, on the recorded cases. This is a test, not a proof.

Version 1 covers a branch that is not the default, so it does not count; where nothing else covers the routine, the list marks it as `other branch`. `VERDISINT` counts as defined and matched for the two integrals that the step uses. `SUVERTFEB`, `SUVFE_MATRIX` and `SETGP2VFE` count for the matrix of these integrals in any basis, not for the derivative operators they can also build. `SUVFE_KNOT`, `SUVFE_BASIS`, `SUVFE_CPSPLINES` and `SUVFE_IMPLICITBC` count for the functions they represent with the default cubic splines. The sampling step that stores each of them as polynomials, and the positions of their maxima, which nothing uses, are not included. `SUPOLF` counts for its formulas in exact arithmetic: the scaling against underflow and the replacement of small results are not included. `SUGAW` and `GAWL` do not count: one step of the iteration is written, but not the first guess and the loop, and convergence is not proved. `SUVFE_OPER_SETUP` and `SUNH_VERTFESPLINE`, which only choose sizes, points and conditions, do not count, and neither does `SUVERT`, of which only the default levels are written. Every later pull request that changes a count updates this table, the list and the README.

## 6. Documents

- *IFS Documentation – Cy48r1, Part III: Dynamics and Numerical Procedures*, ECMWF, 2023, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cited above as "Part III" with the section number; its content is paraphrased. We checked sections 2.2.2, 2.2.4, 2.2.7, 2.2.11, 3.1.6 and 3.2.3 to 3.2.7 against this map. Where the documentation and the code differ, we follow the code and say so. It describes the operational setup, which is not always the default. Two differences found so far. Section 3.2.6 ends the correction of water fields with a rescaling that the code leaves off by default. Section 3.1.6 puts the Coriolis terms into the advected wind and names the implicit treatment only as an alternative, while the code's default is the implicit one (`LIMPF=.TRUE.`, `LADVF=.FALSE.` in `sudyn.F90`). It leaves the construction of the new finite-element operators to Vivoda et al. (2018).
- The part on physical processes is needed before step 7, and the part on waves before step 8. We have not read them.

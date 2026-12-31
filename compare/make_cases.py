#!/usr/bin/env python3
"""Write the comparison inputs. Usage: make_cases.py OUTPUT_DIR

The level coefficients are synthetic, not an operational table. The input
format is described in fortran/driver.F90.
"""
import math
import pathlib
import struct
import sys

TOPPRES = 0.1  # Pa, as set in suvv1.F90
RD = 1000.0 * (6.0221367e23 * 1.380658e-23) / 28.9644  # as in yomcst.F90
REFERENCE = 101325.0  # Pa


def bits(x):
    return struct.pack(">d", x).hex()


def levels(n, top):
    """Hybrid coefficients: pure pressure aloft, following the surface below."""
    a, b = [], []
    for k in range(n + 1):
        x = k / n
        weight = max(0.0, (x - 0.2) / 0.8) ** 2
        a.append(top + (REFERENCE - top) * x**1.5 - weight * REFERENCE)
        b.append(weight)
    a[0], b[0], a[n], b[n] = top, 0.0, 0.0, 1.0
    return a, b


def sigma_levels(n, top):
    """All levels follow the surface, so B[1] > 0 and rtgr is not zero at the top."""
    return [top * (1 - k / n) for k in range(n + 1)], [k / n for k in range(n + 1)]


def temperature(n, kind, column):
    if kind == "isothermal":
        return [250.0 + 10.0 * column] * n
    return [
        215.0 + 75.0 * ((k + 0.5) / n) ** 2 + 5.0 * math.sin(1.7 * k + column)
        for k in range(n)
    ]


def main():
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    columns = [(101325.0, 0.0), (85000.0, 14000.0), (52000.0, 50000.0)]
    grids = [(f"L{n}", levels, n) for n in (10, 60, 137)] + [("L10sigma", sigma_levels, 10)]
    for grid, coefficients, n in grids:
        for top in (0.0, 1.0):
            a, b = coefficients(n, top)
            assert b[0] == 0.0 and (a[n], b[n]) == (0.0, 1.0)
            for ps, _ in columns:
                p = [x + y * ps for x, y in zip(a, b)]
                assert all(u < v for u, v in zip(p, p[1:])), (n, top, ps)
            for kind in ("isothermal", "varying"):
                for mean in (0, 1):
                    for name, alpha in (("one", 1.0), ("ln2", math.log(2.0))):
                        numbers = [TOPPRES, alpha, RD, *a, *b]
                        for i, (ps, phis) in enumerate(columns):
                            numbers += [ps, phis, *temperature(n, kind, i)]
                        case = f"{grid}-top{top:g}-{kind}-mean{mean}-{name}"
                        lines = [f"{n} {len(columns)} {mean}", *map(bits, numbers)]
                        (out / f"{case}.in").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Rebuild the finite-element integral of OpenIFS with 60 digits and compare it with the program.
Usage: reference.py DRIVER_OUTPUT...

The operator is built as described at the top of Bjerknes/Column/TwoLevels.lean, for any number of
layers: fit a cubic spline with zero slope at both ends, integrate it, project the integral onto
cubic splines that vanish at the top, evaluate. The same numbers then give the size of the two
energy errors that Bjerknes/Column/VerticalOperator.lean defines.
"""
import math
import struct
import sys
from decimal import Decimal as D, getcontext

getcontext().prec = 60
ORDER = 4
P00 = D(101325)
SURFACE = (D(50000), D(110000))  # range of surface pressure for the check of level pressures
LIMIT = 1e-12  # largest accepted difference, relative to the largest value of the quantity


# Polynomials are lists of coefficients, lowest power first.
def add(p, q):
    n = max(len(p), len(q))
    p, q = p + [D(0)] * (n - len(p)), q + [D(0)] * (n - len(q))
    return [x + y for x, y in zip(p, q)]


def mul(p, q):
    r = [D(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def value(p, x):
    r = D(0)
    for c in reversed(p):
        r = r * x + c
    return r


def integral(p):
    return [D(0)] + [c / (i + 1) for i, c in enumerate(p)]


def slope(p):
    return [i * c for i, c in enumerate(p)][1:]


def area(p, a, b):
    q = integral(p)
    return value(q, b) - value(q, a)


def knots(size, eta):
    """SUVFE_KNOT: ORDER knots at each end, the others at equal steps in level number."""
    inner, m = size - ORDER, len(eta)
    stretch = D(m - 2 - inner) / 2
    out = [D(0)] * ORDER
    for i in range(1, inner + 1):
        z = (i + stretch) / (inner + 1 + 2 * stretch) * (m - 1)
        j = min(int(z), m - 2)
        out.append(eta[j] + (z - j) * (eta[j + 1] - eta[j]))
    return out + [D(1)] * ORDER


def splines(t):
    """B-splines on the knots t, each as {interval: polynomial in eta} (Cox-de Boor)."""
    basis = [{i: [D(1)]} if t[i + 1] > t[i] else {} for i in range(len(t) - 1)]
    for k in range(2, ORDER + 1):
        new = []
        for i in range(len(t) - k):
            s = {}
            for b, a, h in ((basis[i], t[i], t[i + k - 1] - t[i]),
                            (basis[i + 1], t[i + k], t[i + 1] - t[i + k])):
                for where, p in b.items():
                    s[where] = add(s.get(where, []), mul(p, [-a / h, 1 / h]))
            new.append(s)
        basis = new
    return basis


def interval(t, x):
    return max(i for i in range(len(t) - 1) if t[i] < t[i + 1] and t[i] <= x <= t[i + 1])


def solve(a, b):
    """Solve a x = b for a matrix b by elimination with row exchange."""
    n = len(a)
    m = [list(p) + list(q) for p, q in zip(a, b)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(m[r][c]))
        m[c], m[p] = m[p], m[c]
        m[c] = [x / m[c][c] if x else x for x in m[c]]
        for r in range(n):
            f = m[r][c]
            if r != c and f:
                m[r] = [x - f * y if y else x for x, y in zip(m[r], m[c])]
    return [r[n:] for r in m]


def product(a, b):
    columns = list(zip(*b))
    return [[sum((x * y for x, y in zip(r, c) if x and y), D(0)) for c in columns] for r in a]


def operator(half):
    """RINTBF11 without its two outer columns, for given half levels in eta."""
    full = [(a + b) / 2 for a, b in zip(half, half[1:])]
    points = [D(0)] + full + [D(1)]
    size = len(points)
    t_in, t_out = knots(size, points), knots(size + 1, points)
    b_in, b_out = splines(t_in), splines(t_out)[1:]  # the first does not vanish at the top
    mass = [[D(0)] * size for _ in range(size)]
    load = [[D(0)] * size for _ in range(size)]
    done = [D(0)] * size  # integrals of the input splines down to the current interval
    grid = sorted(set(t_in + t_out))
    for a, b in zip(grid, grid[1:]):
        i_in, i_out = interval(t_in, (a + b) / 2), interval(t_out, (a + b) / 2)
        weights = [(i, s[i_out]) for i, s in enumerate(b_out) if i_out in s]
        running = []
        for j, s in enumerate(b_in):
            if i_in in s:
                p = integral(s[i_in])
                running.append((j, add(p, [done[j] - value(p, a)])))
            elif done[j]:
                running.append((j, [done[j]]))
        for i, w in weights:
            for j, q in weights:
                mass[i][j] += area(mul(w, q), a, b)
            for j, q in running:
                load[i][j] += area(mul(w, q), a, b)
        for j, s in enumerate(b_in):
            if i_in in s:
                done[j] += area(s[i_in], a, b)
    fit = []
    for k, x in enumerate(points):
        i = interval(t_in, x)
        row = [s.get(i, [D(0)]) for s in b_in]
        fit.append([value(slope(p) if k in (0, size - 1) else p, x) for p in row])
    at = [[value(s.get(interval(t_out, x), [D(0)]), x) for s in b_out] for x in points[1:]]
    unit = [[D(int(i == j)) for j in range(size)] for i in range(size)]
    matrix = product(at, product(solve(mass, load), solve(fit, unit)))
    return [row[1:-1] for row in matrix]


def apply(m, x):
    return [sum((a * b for a, b in zip(row, x)), D(0)) for row in m]


def adjust(m, r, a, b):
    """SUVFE_ADJUST_AB: layer differences that integrate to exactly 0 and 1, and full levels."""
    da = [(y - x) * c for x, y, c in zip(a, a[1:], r)]
    db = [(y - x) * c for x, y, c in zip(b, b[1:], r)]
    total = apply(m, db)[-1]
    db = [x / total for x in db]
    total = apply(m, [x / P00 + y for x, y in zip(da, db)])[-1]
    da = [P00 * ((x / P00 + y) / total - y) for x, y in zip(da, db)]
    return da, db, apply(m, da)[:-1], apply(m, db)[:-1]


def read(path):
    data = {}
    for line in open(path):
        name, row, column, bits = line.split()
        x = D(struct.unpack(">d", bytes.fromhex(bits))[0])
        data.setdefault((name, int(column)), []).append(x)
    return data


def energy(m, r, dp, p, t):
    """Error of the energy conversion, relative to its value for uniform divergence: first for
    uniform divergence, where it equals the error of the stored energy, then the largest error for
    any divergence that is nowhere larger. Last, the layer that contributes most."""
    n, w = len(dp), m[-1]
    x = [a * b * c / d for a, b, c, d in zip(t, dp, r, p)]
    total = sum(w[k] * dp[k] * r[k] * t[k] for k in range(n))
    sums = apply(m, x)
    parts = [dp[k] * r[k] * (w[k] * (sums[-1] - sums[k])
                             - sum(w[j] * x[j] * m[j][k] for j in range(n))) for k in range(n)]
    largest = max(range(n), key=lambda k: abs(parts[k]))
    return float(sum(parts) / total), float(sum(abs(e) for e in parts) / total), largest + 1


def share(m, r, da, db, sides, ps):
    """Left side of the sufficient condition `levelPressure_mem` in Bjerknes/Column/LevelPressure.lean,
    divided by half the thickness of the layer: the largest value over all layers. Below 1, every
    level pressure lies inside its layer."""
    dp = [x + y * ps for x, y in zip(da, db)]
    if min(dp) <= 0:
        sys.exit("a layer has no positive thickness")
    rate = [x * y for x, y in zip(dp, r)]
    above = [sum(dp[:k], D(0)) for k in range(len(dp) + 1)]
    gap = [abs(x - y) for x, y in zip(sides, above, strict=True)]
    return max((sum(abs(m[k][j] - (1 / r[j] if j < k else 0)) * abs(rate[j] - rate[k])
                    for j in range(len(dp))) + max(gap[k], gap[k + 1])) / (dp[k] / 2)
               for k in range(len(dp)))


def smallest_pivot(m, r, dp, p):
    """Smallest pivot of the weighted form of the semi-implicit matrix, divided by the largest entry of
    the form. If it is positive, the form is positive and `isUnit_siSystem` in
    Bjerknes/Dynamics/SemiImplicitMatrix.lean applies. The common factor R Tr is left out."""
    n, kappa, ps = len(dp), D(2) / 7, apply(m, [x * y for x, y in zip(dp, r)])[-1]
    w = [m[-1][k] * dp[k] * r[k] for k in range(n)]
    if min(w) <= 0:
        sys.exit("a layer has no positive weight")
    tau = [[kappa * m[k][j] * dp[j] * r[j] / p[k] for j in range(n)] for k in range(n)]
    below = [[(m[-1][j] - m[k][j]) * dp[j] / p[j] * r[j] for j in range(n)] for k in range(n)]
    b = [[x + m[-1][j] * dp[j] * r[j] / ps for j, x in enumerate(row)] for row in product(below, tau)]
    form = [[w[i] * b[i][j] + w[j] * b[j][i] for j in range(n)] for i in range(n)]
    largest = max(abs(x) for row in form for x in row)
    pivots = []
    for c in range(n):
        pivots.append(form[c][c] / largest)
        for i in range(c + 1, n):
            f = form[i][c] / form[c][c]
            form[i] = [x - f * y for x, y in zip(form[i], form[c])]
    return min(pivots)


def main():
    worst, rows, shares, pivots = {}, [], [], []
    # Copied from `twoLevelMatrix` in Bjerknes/Column/TwoLevels.lean.
    two = [["81129/283360", "-10289/283360"], ["21717/40480", "8643/40480"],
           ["1767/3542", "1775/3542"]]

    def check(name, got, want):
        scale = max(abs(x) for x in want)
        gap = float(max(abs(x - y) for x, y in zip(got, want, strict=True)) / scale)
        worst[name] = max(worst.get(name, 0.0), gap)

    for path in sys.argv[1:]:
        d = read(path)
        half = d["eta_half", 0]
        surface = d["a_half", 0][-1] + d["b_half", 0][-1] * P00
        if surface != P00 or min(d["pressure", 1]) <= 0 or max(d["pressure", 1]) >= P00:
            sys.exit(f"{path}: the level coefficients are not those of an atmosphere")
        n = len(half) - 1
        formula = [D(k) / n / 2 + (1 - D(math.cos(math.pi * k / n))) / 4 for k in range(n + 1)]
        check("half levels in eta", half, formula)
        r = [1 / (b - a) for a, b in zip(half, half[1:])]
        m = operator(half)
        if n == 2:
            lean = [[D(a) / D(b) for a, b in (s.split("/") for s in row)] for row in two]
            check("two layers: reference and Lean", sum(m, []), sum(lean, []))
        got = [d["matrix", j] for j in range(1, n + 1)]
        check("integral matrix", sum(got, []), [m[i][j] for j in range(n) for i in range(n + 1)])
        da, db, af, bf = adjust(m, r, d["a_half", 0], d["b_half", 0])
        da, db = [x / c for x, c in zip(da, r)], [x / c for x, c in zip(db, r)]
        for name, want in (("dela", da), ("delb", db), ("a_full", af), ("b_full", bf)):
            check(f"`{name}`", d[name, 0], want)
        for ps in SURFACE:  # level and sides are linear in ps, so the two ends are enough
            sides = [x + y * ps for x, y in zip(d["a_half", 0], d["b_half", 0], strict=True)]
            level = [x + y * ps for x, y in zip(d["a_full", 0], d["b_full", 0], strict=True)]
            if not all(x < p < y for x, p, y in zip(sides[:-1], level, sides[1:], strict=True)):
                sys.exit(f"{path}: a level pressure is outside its layer at {ps} Pa")
            shares.append((n, ps, share(m, r, da, db, sides, ps)))
            if shares[-1][2] >= 1:
                sys.exit(f"{path}: the sufficient condition fails at {ps} Pa")
        ps = D(100000)  # SIPR
        pivots.append((n, smallest_pivot(m, r, [x + y * ps for x, y in zip(da, db)],
                                         [x + y * ps for x, y in zip(af, bf)])))
        if pivots[-1][1] <= 0:
            sys.exit(f"{path}: the form of the semi-implicit matrix is not positive")
        row = [str(n)]
        for c in (1, 2):
            t = d["temperature", c]
            dp = [x + y * P00 for x, y in zip(da, db)]
            p = [x + y * P00 for x, y in zip(af, bf)]
            delta = [x / y for x, y in zip(dp, p)]
            s = apply(m, [287 * x * y * z for x, y, z in zip(t, delta, r)])
            check("full-level pressure", d["pressure", c], p)
            check("`delta`", d["delta", c], delta)
            check("geopotential", d["geopotential", c], [s[-1] - x for x in s[:-1]])
            if c == 2:
                same, worst_case, layer = energy(m, r, dp, p, t)
                row += [f"{100 * same:.3f} %", f"{100 * worst_case:.3f} %", str(layer)]
        rows.append(row)

    print("| Quantity | Largest relative difference |\n|---|---|")
    for name, gap in worst.items():
        print(f"| {name} | {gap:.1e} |")
    print(f"\nLevel pressures lie inside their layers from {SURFACE[0]} to {SURFACE[1]} Pa.")
    print("\n| Layers | Surface pressure (Pa) | Share of the half layer |\n|---|---|---|")
    for n, ps, x in shares:
        print(f"| {n} | {ps} | {100 * x:.1f} % |")
    print("\n| Layers | Error, uniform divergence | Largest error, any divergence | Worst layer |")
    print("|---|---|---|---|")
    for row in rows:
        print("| " + " | ".join(row) + " |")
    print("\n| Layers | Smallest pivot of the semi-implicit form |\n|---|---|")
    for n, x in pivots:
        print(f"| {n} | {x:.1e} |")
    if max(worst.values()) > LIMIT:
        sys.exit(f"A difference exceeds {LIMIT}.")


if __name__ == "__main__":
    main()

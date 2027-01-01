"""Compare the results of the three builds of fixtest.sh. Usage: fixtest.py BUILD_DIR"""
import array
import ctypes
import sys

LEVELS, COLUMNS, DT = 137, 100, 3600.0
N = LEVELS * COLUMNS
CASES = ["rates of liquid and ice as in the data", "rates of liquid and ice from the dynamics only",
         "the same with made-up forcing"]


def read(path):
    a = array.array("d")
    with open(path, "rb") as f:
        a.frombytes(f.read())
    return a


def single(x):
    return ctypes.c_float(x).value


base = sys.argv[1]
clv, half = read(f"{base}/data/input_PCLV.dat"), read(f"{base}/data/input_PAPH.dat")
for precision, r, eps in ("double", float, 2.0**-53), ("single", single, 2.0**-24):
    rd = r(1000 * r(r(6.0221367e23) * r(1.380658e-23)) / r(28.9644))
    cp = 3.5 * rd
    lv, ls = 2.5008e6 / cp, 2.8345e6 / cp
    files = {v: read(f"{base}/{precision}-{v}/satadj.bin") for v in ("original", "changed", "off")}
    print(f"\n### {precision} precision\n")
    for case, title in enumerate(CASES):
        start = 7 * N * case
        out = {v: [files[v][start + j * N:start + (j + 1) * N] for j in range(5)] for v in files}
        rates = [files["original"][start + (5 + j) * N:start + (6 + j) * N] for j in range(2)]

        def state(kind, i):  # ZL or ZI
            return r(r(clv[kind * N + i]) + r(DT * rates[kind][i]))

        def after(v, kind, i):  # ZL_ADJ or ZI_ADJ with the rate that the build returns
            return r(state(kind, i) + r(out[v][3 + kind][i] * DT))

        acted = [(i, kind) for i in range(N) for kind in (0, 1) if after("off", kind, i) < 0]
        points = {i for i, _ in acted}
        same = sum(all(out[v][j][i] == out["off"][j][i] for v in ("original", "changed") for j in range(5))
                   for i in range(N) if i not in points)
        print(f"**{title}.** The clean-up acts {len(acted)} times, at {len(points)} of {N} points.\n")
        if acted:
            print(f"- Before it the most negative amount is {min(after('off', k, i) for i, k in acted):.2e} kg/kg.")
        for v in ("original", "changed"):
            left = [(abs(after(v, k, i)), abs(after(v, k, i)) / (eps * abs(state(k, i))) if state(k, i) else 0.0)
                    for i, k in acted]
            if left:
                exact = sum(x == 0 for x, _ in left)
                print(f"- {v}: afterwards at most {max(x for x, _ in left):.2e} kg/kg is left, that is, "
                      f"{max(y for _, y in left):.3g} rounding units of the amount before the routine; exactly 0 in "
                      f"{exact} of {len(left)} cases.")
        print(f"- Points without clean-up: {same} of {N - len(points)} have bitwise the same five results in all builds.")
        for v in ("original", "changed", "off"):
            t, q, _, l, ice = out[v]
            water = max(abs(q[i] + l[i] + ice[i]) / max(abs(q[i]), abs(l[i]), abs(ice[i]), 1e-300) for i in range(N))
            heat = max(abs(t[i] - lv * l[i] - ls * ice[i])
                       / max(abs(t[i]), lv * abs(l[i]), ls * abs(ice[i]), 1e-300) for i in range(N))
            column = lambda f: max(abs(sum(f(c + COLUMNS * k) * DT * (half[c + COLUMNS * (k + 1)] - half[c + COLUMNS * k])
                                           / 9.80665 for k in range(LEVELS))) for c in range(COLUMNS))
            print(f"- {v}: largest imbalance at a point, relative to the largest term: water {water:.1e}, heat {heat:.1e}. "
                  f"Largest imbalance of a column: water {column(lambda i: q[i] + l[i] + ice[i]):.1e} kg/m2, "
                  f"heat {column(lambda i: cp * (t[i] - lv * l[i] - ls * ice[i])):.1e} J/m2.")
        big = [max(DT * abs(out["original"][j][i] - out["changed"][j][i]) for i in range(N)) for j in (0, 1)]
        print(f"- Largest difference between the two: temperature {big[0]:.2e} K, vapour {big[1]:.2e} kg/kg.\n")

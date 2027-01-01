"""Compare the results of the builds of fluxtest.sh, and look at the reference output of ecmwf-ifs/dwarf-p-cloudsc.
Usage: fluxtest.py BUILD_DIR"""
import array
import ctypes
import sys

LEVELS, COLUMNS, DT, G, DAY = 137, 100, 3600.0, 9.80665, 86400.0
N = LEVELS * COLUMNS
NAMES = ["PFSQLF", "PFSQIF", "PFCQNNG", "PFCQLNG", "PFSQRF", "PFSQSF", "PFCQRNG", "PFCQSNG"]
# The flux that is wrong, the one that its sum starts from, and the kind of water (the index in PCLV).
RUNNING = [("PFSQRF", "PFSQLF", 2), ("PFSQSF", "PFSQIF", 3), ("PFCQRNG", "PFCQLNG", 2), ("PFCQSNG", "PFCQNNG", 3)]
RLMIN = 1e-8
CASES = ["the state in the data, without rain", "a made-up warmer and moister state with rain"]
SIZES = [("ph", N + COLUMNS), ("clv", 5 * N), ("tclv", 5 * N), ("flux", 14 * (N + COLUMNS)), ("t", N), ("q", N), ("a", N),
         ("cld", 5 * N), ("lude", N), ("cover", N), ("fsd", N), ("rainfrac", COLUMNS), ("extra", N), ("eis", COLUMNS)]


def read(path):
    a = array.array("d")
    with open(path, "rb") as f:
        a.frombytes(f.read())
    return a


def single(x):
    return ctypes.c_float(x).value


def rms(x):
    return (sum(v * v for v in x) / len(x)) ** 0.5


def largest(x):
    return max(map(abs, x))


def split(data):
    """The output of one call for each of the two states."""
    size = sum(n for _, n in SIZES)
    assert len(data) == len(CASES) * size
    states = []
    for case in range(len(CASES)):
        at, state = case * size, {}
        for name, n in SIZES:
            state[name] = data[at:at + n]
            at += n
        for i, name in enumerate(NAMES):
            state[name] = state["flux"][i * (N + COLUMNS):(i + 1) * (N + COLUMNS)]
        states.append(state)
    return states


base = sys.argv[1]
failed = []
print("## The change\n")
for version in ("main", "48r1.1"):
    for precision, r, eps in ("double", float, 2.0**-53), ("single", single, 2.0**-24):
        original, changed = (split(read(f"{base}/{version}-{precision}-{v}/out.bin")) for v in ("original", "changed"))
        for case, title in enumerate(CASES):
            o, c = original[case], changed[case]
            print(f"\n**{version}, {precision} precision, {title}.**\n")
            # Everything except the four fluxes: bytes, so that the sign of zero and NaN count.
            four = {NAMES.index(w) for w, _, _ in RUNNING}
            differ = [n for n, _ in SIZES if n != "flux" and o[n].tobytes() != c[n].tobytes()]
            differ += [f"flux {i + 1}" for i in range(14) if i not in four and
                       o["flux"][i * (N + COLUMNS):(i + 1) * (N + COLUMNS)].tobytes()
                       != c["flux"][i * (N + COLUMNS):(i + 1) * (N + COLUMNS)].tobytes()]
            print(f"- All other output is bitwise the same with and without the change: {'no: ' + str(differ) if differ else 'yes'}.")
            if differ:
                failed.append((version, precision, title, differ))
            if any(x != x or abs(x) == float("inf") for s in (o, c) for n, _ in SIZES for x in s[n]):
                failed.append((version, precision, title, "not a number"))
            print("\n| Flux | Largest, running sum of its own increments | Largest, present code | Largest error, present code "
                  "| rms error / rms flux, present code | Largest error with the change, in rounding units of what was summed |")
            print("|---|---:|---:|---:|---:|---:|")
            for wrong, start, kind in RUNNING:
                right, before, after, units = [], [], [], 0.0
                for col in range(COLUMNS):
                    total = passed = 0.0
                    for k in range(LEVELS):
                        i, below = kind * N + k * COLUMNS + col, (k + 1) * COLUMNS + col
                        dp = o["ph"][below] - o["ph"][k * COLUMNS + col]
                        # The change of rain or snow in the scheme, from the tendency that it returns; or what it removed
                        # at the start because it was below RLMIN, from the input.
                        if wrong.startswith("PFSQ"):
                            amount = o["cld"][i] * DT
                            size = abs(r(o["clv"][i] + r(DT * o["tclv"][i]))) + abs(amount)
                        else:
                            x = r(o["clv"][i] + r(DT * o["tclv"][i]))
                            amount = x if x < r(RLMIN) else 0.0
                            size = abs(amount)
                        total -= amount * dp / (G * DT)
                        passed += size * dp / (G * DT)
                        right.append(total)
                        before.append(o[wrong][below])
                        after.append(c[wrong][below])
                        if passed:
                            units = max(units, abs(c[wrong][below] - total) / (eps * passed))
                        elif c[wrong][below] != 0:
                            units = float("inf")
                if units > 300:
                    failed.append((version, precision, title, wrong, units))
                error = [a - b for a, b in zip(before, right)]
                share = f"{rms(error) / rms(right):.2g}" if rms(right) else "-"
                print(f"| `{wrong}` | {largest(right) * DAY:.3g} | {largest(before) * DAY:.3g} | {largest(error) * DAY:.3g} "
                      f"| {share} | {units:.2g} |")
print("\nFluxes in kg/m2 per day.\n")

print("## The reference output of dwarf-p-cloudsc\n")
ref = {n: read(f"{base}/data/reference_{n}.dat") for w, s, _ in RUNNING for n in (w, s)}
ph, cld = read(f"{base}/data/input_PAPH.dat"), read(f"{base}/data/reference_TENDENCY_LOC_CLD.dat")
print("The same four lines are in `src/cloudsc_fortran/cloudsc.F90` there. The increments of each layer are taken from the "
      "output, as the flux minus the other flux above.\n")
print("| Flux | Largest, running sum of its own increments | Largest in the reference | Largest error | rms error / rms flux "
      "| Increments against the tendency of rain or snow: largest difference / largest increment |")
print("|---|---:|---:|---:|---:|---:|")
for wrong, start, kind in RUNNING:
    right, given, off, inc = [], [], 0.0, 0.0
    for col in range(COLUMNS):
        total = 0.0
        for k in range(LEVELS):
            below = (k + 1) * COLUMNS + col
            d = ref[wrong][below] - ref[start][k * COLUMNS + col]
            total += d
            right.append(total)
            given.append(ref[wrong][below])
            inc = max(inc, abs(d))
            tendency = -cld[kind * N + k * COLUMNS + col] * (ph[below] - ph[k * COLUMNS + col]) / G
            off = max(off, abs(d - tendency))
    error = [a - b for a, b in zip(given, right)]
    share = f"{rms(error) / rms(right):.2g}" if rms(right) else "-"
    check = f"{off:.1e} / {inc:.1e}" if wrong.startswith("PFSQ") else "-"
    if wrong.startswith("PFSQ") and off > 1e-12 * max(inc, 1e-12):
        failed.append(("reference", wrong, off))
    print(f"| `{wrong}` | {largest(right) * DAY:.3g} | {largest(given) * DAY:.3g} | {largest(error) * DAY:.3g} | {share} "
          f"| {check} |")
if failed:
    sys.exit(f"FAILED: {failed}")
print("\nAll checks passed.")

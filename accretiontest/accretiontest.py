"""Compare the results of the builds of accretiontest.sh, and the rain that snow and ice collect with the integral over the
two size distributions. Usage: accretiontest.py BUILD_DIR"""
import array
import ctypes
import sys
from math import exp, factorial, log, pi

LEVELS, COLUMNS, DAY = 137, 100, 86400.0
N = LEVELS * COLUMNS
FLUX = N + COLUMNS
CASES = ["the state in the data, which has no rain", "the same with rain and snow",
         "with rain and snow, 15 K warmer and moister"]
SIZES = [("ph", FLUX), ("clv", 5 * N), ("tclv", 5 * N), ("flux", 14 * FLUX), ("t", N), ("q", N), ("a", N), ("cld", 5 * N),
         ("lude", N), ("cover", N), ("fsd", N), ("rainfrac", COLUMNS), ("extra", N), ("eis", COLUMNS)]
RECORDED = ["rho", "cover", "rain", "snow", "ice", "v_rain", "v_snow", "v_ice", "by_snow", "by_ice"]
WATER = 1000.0  # kg/m3


def read(path):
    a = array.array("d")
    with open(path, "rb") as f:
        a.frombytes(f.read())
    return a


def split(data):
    """The output of one call for each state."""
    size = sum(n for _, n in SIZES)
    assert len(data) == len(CASES) * size
    states = []
    for case in range(len(CASES)):
        at, state = case * size, {}
        for name, n in SIZES:
            state[name] = data[at:at + n]
            at += n
        states.append(state)
    return states


def records(data):
    """For each state, the layers from the top of the scheme down; for each layer, the recorded variables."""
    layer = len(RECORDED) * COLUMNS
    count, rest = divmod(len(data), layer * len(CASES))
    assert rest == 0 and 0 < count <= LEVELS
    return [{LEVELS - count + k: {name: data[((case * count + k) * len(RECORDED) + i) * COLUMNS:][:COLUMNS]
                                  for i, name in enumerate(RECORDED)} for k in range(count)} for case in range(len(CASES))]


def gamma(x):
    """The gamma function as fcgeneralized_gamma.F90 computes it in double precision, for x > 0. The constants in that file
    have no kind, so they are rounded to single precision, and the result is off by about 1e-7."""
    def single(y):
        return ctypes.c_float(y).value
    series = single(1.000000000190015) + sum(single(a) / (i + x) for i, a in enumerate(
        (76.18009172947146, -86.50532032941677, 24.01409824083091, -1.231739572450155, 0.1208650973866179e-2,
         -0.5395239384953e-5), 1))
    return exp((x + 0.5) * log(x + 5.5) - (x + 5.5) + log(single(2.5066282746310005) * series / x))


def distributions(rho, rain, frozen):
    """Number per volume of air and per diameter: n exp(-l D), with n in m-4 and l in 1/m. The mass of a drop is
    WATER pi/6 D^3 and that of a snow or ice particle 0.069 D^2. Each distribution holds the mass rho times the water per
    kg of air. The constants and the gamma function in l are those of sucldp.F90."""
    lr = (WATER * pi / 6 * 0.22 * gamma(4.0) / (rho * rain)) ** (1 / (4 - 2.2))
    ls = (0.069 * 2.0e6 * gamma(3.0) / (rho * frozen)) ** (1 / 3)
    return 0.22 * lr**2.2, lr, 2.0e6, ls


def swept(nr, lr, ns, ls):
    """Mass of rain per volume of air that the other particles sweep out, per second and per speed difference: the integral
    of pi/4 (x+y)^2 WATER pi/6 x^3 nr exp(-lr x) ns exp(-ls y) over both diameters, from the integrals of x^n exp(-l x)."""
    def moment(n, l):
        return factorial(n) / l ** (n + 1)
    return (pi / 4 * WATER * pi / 6 * nr * ns
            * (moment(5, lr) * moment(0, ls) + 2 * moment(4, lr) * moment(1, ls) + moment(3, lr) * moment(2, ls)))


def swept_numerically(nr, lr, ns, ls, panels=400, end=45.0):
    """The same integral by Simpson's rule."""
    h = end / panels
    weight = [h / 3 * (1 if i in (0, panels) else 4 if i % 2 else 2) * exp(-i * h) for i in range(panels + 1)]
    total = 0.0
    for i in range(1, panels + 1):
        x = i * h / lr
        total += weight[i] * x**3 * sum(w * (x + j * h / ls) ** 2 for j, w in enumerate(weight))
    return pi / 4 * WATER * pi / 6 * nr * ns * total / (lr * ls)


def correct(r, c, kind, step):
    """kg of rain per kg of air that snow or ice collects in a step, as a mean over the grid box."""
    frozen, speed, efficiency = ("snow", "v_snow", 1.0) if kind == "by_snow" else ("ice", "v_ice", 0.1)
    d = distributions(r["rho"][c], r["rain"][c], r[frozen][c])
    fall = max(abs(r["v_rain"][c] - r[speed][c]), (r["v_rain"][c] + r[speed][c]) / 8)
    return r["cover"][c] * step * efficiency * fall * swept(*d) / r["rho"][c], d


def first_layers(record):
    """For each column the first layer in which rain is collected."""
    first = [LEVELS] * COLUMNS
    for k in sorted(record, reverse=True):
        for c in range(COLUMNS):
            if record[k]["by_snow"][c] != 0 or record[k]["by_ice"][c] != 0:
                first[c] = k
    return first


base = sys.argv[1]
print("Correct means the integral over the two size distributions, divided by the air density. The intercepts are taken per m3 of air, "
      "as sucldp.F90 gives them for snow.")
failed = []
numerical, checked = 0.0, 0


def check(ok, *what):
    if not ok:
        failed.append(what)


for version in ("main", "48r1.1"):
    for precision, tolerance in ("double", 1e-12), ("single", 3e-5):
        print(f"\n## {version}, {precision} precision\n")
        print("| Time step, s | State | Points where snow / ice collects rain | Air density, kg/m3 | Present code / correct "
              "| Present code / correct / density^2 - 1, largest | With the change / correct - 1, largest "
              "| Values compared where nothing is collected at or above the point; not bitwise equal "
              "| Rain at the surface, present / with the change, kg/m2 per day | Snow at the surface | "
              "Largest change of the temperature tendency, K per day |")
        print("|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        for step in (3600, 900):
            name = f"{base}/{version}-{precision}"
            raw = {v: read(f"{name}-{v}/out-{step}.bin") for v in ("original", "changed", "original-recorded", "changed-recorded")}
            for v in ("original", "changed"):
                check(raw[v].tobytes() == raw[v + "-recorded"].tobytes(), version, precision, step, v, "recording changes the results")
            old, new = split(raw["original"]), split(raw["changed"])
            old_r, new_r = (records(read(f"{name}-{v}-recorded/record-{step}.bin")) for v in ("original", "changed"))
            for case, title in enumerate(CASES):
                o, c = old[case], new[case]
                points, rho, ratio, off_old, off_new = {"by_snow": 0, "by_ice": 0}, [], [], 0.0, 0.0
                for k in old_r[case]:
                    for col in range(COLUMNS):
                        for kind in points:
                            check((old_r[case][k][kind][col] == 0) == (new_r[case][k][kind][col] == 0), version, precision, step,
                                  title, "collected in one build only", k, col)
                            for r, is_old in (old_r[case][k], True), (new_r[case][k], False):
                                if r[kind][col] == 0:
                                    continue
                                want, d = correct(r, col, kind, step)
                                if is_old:
                                    points[kind] += 1
                                    rho.append(r["rho"][col])
                                    ratio.append(r[kind][col] / want)
                                    off_old = max(off_old, abs(ratio[-1] / rho[-1] ** 2 - 1))
                                    if version == "main" and precision == "double" and len(rho) % 997 == 1:
                                        numerical = max(numerical, abs(swept_numerically(*d) / swept(*d) - 1))
                                        checked += 1
                                else:
                                    off_new = max(off_new, abs(r[kind][col] / want - 1))
                check((sum(points.values()) == 0) == (case == 0), version, precision, step, title, "points", points)
                check(off_old < tolerance and off_new < tolerance, version, precision, step, title, off_old, off_new)
                check(all(x == x and abs(x) != float("inf") for s in (o, c) for n, _ in SIZES for x in s[n]), version, precision,
                      step, title, "not a number")
                # Everything above the first layer in which rain is collected, and every column without such a layer.
                first = first_layers(old_r[case])
                check(first == first_layers(new_r[case]), version, precision, step, title, "first layers")
                same = differ = 0
                for n, size in SIZES:
                    for i in range(size):
                        if n in ("rainfrac", "eis"):
                            outside = first[i] == LEVELS
                        elif n in ("ph", "flux"):
                            outside = i % FLUX // COLUMNS <= first[i % COLUMNS]
                        else:
                            outside = i % N // COLUMNS < first[i % COLUMNS]
                        if outside:
                            same += 1
                            differ += o[n][i:i + 1].tobytes() != c[n][i:i + 1].tobytes()
                check(differ == 0, version, precision, step, title, "differ", differ)
                surface = [[sum(s["flux"][i * FLUX + N:(i + 1) * FLUX]) / COLUMNS * DAY for s in (o, c)] for i in (10, 11)]
                warm = max(abs(a - b) for a, b in zip(o["t"], c["t"])) * DAY
                span = (lambda x: f"{min(x):.2f} to {max(x):.2f}" if x else "-")
                print(f"| {step} | {title} | {points['by_snow']} / {points['by_ice']} | {span(rho)} | {span(ratio)} | {off_old:.1e} "
                      f"| {off_new:.1e} | {same}; {differ} | {surface[0][0]:.4g} / {surface[0][1]:.4g} "
                      f"| {surface[1][0]:.4g} / {surface[1][1]:.4g} | {warm:.3g} |")
                if version == "main" and precision == "double" and case > 0:
                    share = {}
                    for k in old_r[case]:
                        for col in range(COLUMNS):
                            r, x = old_r[case][k], new_r[case][k]
                            if r["by_snow"][col] != 0:
                                key = (1 - col % 2, int(r["rho"][col] * 5))
                                share.setdefault(key, []).append(tuple(
                                    (y["by_snow"][col] + y["by_ice"][col]) / (y["rain"][col] * y["cover"][col]) for y in (r, x))
                                    + (r["cover"][col],))
                    if case == 1:
                        tables = []
                    tables.append((step, title, share))
            if version == "main" and precision == "double":
                everything = globals().setdefault("shares", [])
                everything.extend(tables)

print("\n## Collected rain as a share of the rain in the layer (main, double precision)\n")
print("At each point the share before the program limits it, but at most 1; then the mean over the points. The amounts put in are "
      "means over the grid box. The last column counts the points where either share is below 1, so that the limit does not hide "
      "the error.\n")
print("| Time step, s | State | Rain and snow put in, g/kg | Air density, kg/m3 | Points | Cover of rain and snow, median "
      "| Present code | With the change | Not hidden |")
print("|---:|---|---:|---:|---:|---:|---:|---:|---:|")
for step, title, share in shares:
    for (low, b), x in sorted(share.items(), key=lambda e: (-e[0][0], e[0][1])):
        now, then = (sum(min(1.0, y[i]) for y in x) / len(x) for i in (0, 1))
        print(f"| {step} | {title} | {0.01 if low else 0.1} | {b / 5:.1f} to {(b + 1) / 5:.1f} | {len(x)} "
              f"| {sorted(y[2] for y in x)[len(x) // 2]:.2f} | {now:.2f} | {then:.2f} | {sum(min(y[:2]) < 1 for y in x)} |")
print(f"\nThe formula for the integral against Simpson's rule at {checked} of the points: largest relative difference {numerical:.1e}.")
check(checked > 0 and numerical < 1e-5, "Simpson", checked, numerical)
if failed:
    sys.exit(f"FAILED: {failed}")
print("\nAll checks passed.")

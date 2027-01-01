"""Compare CUMASTRN as it is with the changed version (see detrainmenttest.sh), on the same columns.
Usage: detrainmenttest.py run VERSION PRECISION STEP ORIGINAL CHANGED RECORD | detrainmenttest.py report ROWS"""
import array
import json
import sys
from statistics import median

NC, NL, G, DAY = 100, 137, 9.80665, 86400
FIELDS = [("type", 1), ("cape", 1), ("ph", NL + 1), ("q", NL), ("dq", NL), ("dt", NL), ("lude", NL), ("ludeli", 2 * NL),
          ("snde", 2 * NL), ("rain", NL + 1), ("snow", NL + 1), ("mfu", NL)]
SIZE = NC * sum(n for _, n in FIELDS)


def read(name):
    a = array.array("d")
    with open(name, "rb") as f:
        a.frombytes(f.read())
    return a


def split(a, s):
    """The fields of set s; entry [k * NC + i] is column i, level k."""
    o, d = s * SIZE, {}
    for name, n in FIELDS:
        d[name] = a[o:o + n * NC]
        o += n * NC
    return d


def run(version, precision, step, original, changed, record):
    dt = float(step)
    eps = 2.0 ** (-52 if precision == "double" else -23)
    a, b, r = read(original), read(changed), read(record)
    assert len(a) == len(b) and len(a) % SIZE == 0
    assert all(abs(x) < 1e300 for x in a) and all(abs(x) < 1e300 for x in b)
    events, s = {}, None
    for n in range(0, len(r), 4):
        if r[n] < 0:
            s = int(r[n + 1]) - 1
        else:
            key = (s, int(r[n]) - 1, int(r[n + 1]) - 1)
            assert key not in events
            events[key] = (r[n + 2], r[n + 3])
    out = dict(version=version, precision=precision, step=int(step), columns=0, types=[0] * 4, hit_types=[0] * 4, layers=0,
               hit_layers=len(events), capped=sum(z >= p for p, z in events.values()),
               least=[9.0, 9.0], negative=[0, 0], worst_lude=0.0, worst_sum=[0.0, 0.0], worst_water=[0.0, 0.0])
    extra, lost, taken, less, warm, dry = [], [], [], [], [], []
    for s in range(len(a) // SIZE):
        x, y = split(a, s), split(b, s)
        for name in ("type", "cape", "ph", "q", "rain", "snow", "mfu", "snde"):
            assert x[name] == y[name], name
        for i in range(NC):
            t = int(x["type"][i])
            out["columns"] += 1
            out["types"][t] += 1
            hit = [k for k in range(NL) if (s, i, k) in events]
            index = [k * NC + i for k in range(NL)]
            if not hit:
                assert all(x[f][j] == y[f][j] for f in ("dq", "dt", "lude") for j in index)
                assert all(x["ludeli"][j + m] == y["ludeli"][j + m] for j in index for m in (0, NC * NL))
                continue
            assert t > 0
            out["hit_types"][t] += 1
            lude = [[d["lude"][j] for j in index] for d in (x, y)]
            parts = [[d["ludeli"][j] + d["ludeli"][j + NC * NL] for j in index] for d in (x, y)]
            for k in range(NL):
                if k not in hit:
                    assert lude[0][k] == lude[1][k] and parts[0][k] == parts[1][k]
                    continue
                before, size = events[s, i, k]
                assert 0 < size <= before
                j = index[k]
                for m, d in enumerate((x, y)):
                    out["least"][m] = min(out["least"][m], 1 + dt * d["dq"][j] / d["q"][j])
                for m, sign in ((0, 1), (1, -1)):
                    out["worst_lude"] = max(out["worst_lude"], abs(lude[m][k] - (before + sign * size)) / before)
                    out["worst_sum"][m] = max(out["worst_sum"][m], abs(lude[m][k] - parts[m][k]) / before)
            extra.append(DAY * sum(events[s, i, k][1] for k in hit))
            taken.append(DAY * sum(events[s, i, k][0] for k in hit))
            lost.append(DAY * sum(lude[0][k] - parts[0][k] for k in hit))
            less.append(DAY * sum(parts[0][k] - parts[1][k] for k in hit))
            warm.append(max(abs(x["dt"][j] - y["dt"][j]) for j in index) * dt)
            dry.append(max(abs(x["dq"][j] - y["dq"][j]) * dt / x["q"][j] for j in index))
        for m, d in enumerate((x, y)):
            for i in range(NC):
                if not d["type"][i]:
                    continue
                index = [k * NC + i for k in range(NL)]
                mass = [(d["ph"][j + NC] - d["ph"][j]) / G for j in index]
                out["negative"][m] += sum(d["q"][j] + dt * d["dq"][j] < -8 * eps * max(d["q"][j], 1e-8) for j in index)
                if m == 0:
                    out["layers"] += sum(d["mfu"][j] > 0 for j in index)
                # Vapour gained + condensate given to the cloud scheme + precipitation at the surface, and the size of its terms.
                terms = [w * d["dq"][j] for w, j in zip(mass, index)]
                terms += [d[f][j + o] for f in ("ludeli", "snde") for o in (0, NC * NL) for j in index]
                terms += [d["rain"][NL * NC + i], d["snow"][NL * NC + i]]
                out["worst_water"][m] = max(out["worst_water"][m], abs(sum(terms)) * DAY)
    for name, v in (("extra", extra), ("before", taken), ("lost", lost), ("less", less), ("warm", warm), ("dry", dry)):
        out[name] = [median(v), max(v)] if v else None
    print(json.dumps(out))


def report(name):
    rows = [json.loads(line) for line in open(name)]
    print("| Version | Precision | Step, s | Columns | with deep / shallow / mid-level convection | of these, changed | layers "
          "changed / with updraught | humidity < 0 after convection, layers, present / changed |")
    print("|---|---|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        t, h = r["types"], r["hit_types"]
        print(f"| {r['version']} | {r['precision']} | {r['step']} | {r['columns']} | {t[1]} / {t[2]} / {t[3]} | {h[1]} / {h[2]} / "
              f"{h[3]} ({100 * sum(h) / sum(t[1:]):.1f} %) | {r['hit_layers']} / {r['layers']} | {r['negative'][0]} / "
              f"{r['negative'][1]} |")
    print("\nIn the columns that change, median / maximum, in mm per day unless given otherwise:\n")
    print("| Version | Precision | Step, s | Detrainment before the correction, in these layers | Size of the correction | Water lost "
          "by the present code | Liquid + ice to the cloud scheme, present - changed | Largest difference of temperature in a step, K | of humidity, relative |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        v = " | ".join(f"{r[n][0]:.2g} / {r[n][1]:.2g}" for n in ("before", "extra", "lost", "less", "warm", "dry"))
        print(f"| {r['version']} | {r['precision']} | {r['step']} | {v} |")
    print("\nIn the layers that change:\n")
    print("| Version | Precision | Step, s | Layers | of these, detrainment set to zero by the change | Lowest humidity after "
          "convection / before, present / changed |")
    print("|---|---|---:|---:|---:|---:|")
    for r in rows:
        print(f"| {r['version']} | {r['precision']} | {r['step']} | {r['hit_layers']} | {r['capped']} | {r['least'][0]:.2f} / "
              f"{r['least'][1]:.2f} |")
    print("\nLargest error, present / changed:\n")
    print("| Version | Precision | Step, s | detrained water - (liquid + ice), relative | water budget of a column, mm per day | "
          "detrainment against the recorded value + or - the correction, relative |")
    print("|---|---|---:|---:|---:|---:|")
    for r in rows:
        print(f"| {r['version']} | {r['precision']} | {r['step']} | {r['worst_sum'][0]:.2g} / {r['worst_sum'][1]:.2g} | "
              f"{r['worst_water'][0]:.2g} / {r['worst_water'][1]:.2g} | {r['worst_lude']:.2g} |")
    for r in rows:
        double = r["precision"] == "double"
        assert sum(r["hit_types"]) > 0, r
        assert r["worst_lude"] < (1e-14 if double else 1e-5), r
        assert r["worst_sum"][1] < (1e-14 if double else 1e-5), r
        assert r["worst_water"][1] < (1e-10 if double else 1e-2), r


if sys.argv[1] == "run":
    run(*sys.argv[2:])
else:
    report(sys.argv[2])

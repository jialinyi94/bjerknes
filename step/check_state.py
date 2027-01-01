"""check_state.py DIR: read the state after each step and check it against the model's log.

A restart file holds the spectral coefficients as big-endian doubles, in this order: a 4-byte marker,
vorticity, divergence and temperature (each with the level running fastest), then log surface pressure.
Not read here: the spectral height of the ground, the vorticity and divergence of the filtered pressure gradient,
and then grid-point fields, including those of the step before and its departure points.
We recompute the root mean squares that the log prints to 15 digits.
"""
import math
import re
import struct
import sys

LEVELS, WAVES = 19, 21
# Each zonal wavenumber m holds (real, imaginary) pairs for n = m, ..., WAVES; m > 0 counts twice.
WEIGHTS = [w for m in range(WAVES + 1) for _ in range(m, WAVES + 1) for w in ((1, 0) if m == 0 else (2, 2))]
SIZE = len(WEIGHTS)

log = open(f"{sys.argv[1]}/NODE.001_01").read()


def rms(values):
    return math.sqrt(sum(w * x * x for w, x in zip(WEIGHTS, values)))


for step in (1, 2, 3):
    data = open(f"{sys.argv[1]}/srf000000{step:02}00.0001", "rb").read()

    def doubles(start, count):
        return struct.unpack_from(f">{count}d", data, 4 + 8 * start)

    found = []
    for field in range(3):
        values = doubles(field * LEVELS * SIZE, LEVELS * SIZE)
        found.append(sum(rms(values[level::LEVELS]) for level in range(LEVELS)) / LEVELS)
    found.append(rms(doubles(3 * LEVELS * SIZE, SIZE)))

    after = log.split(f"NORMS AT NSTEP CNT4 {step:4}\n")[1]
    pressure = re.search(r"LOG\(PREHYDS\)\s+(\S+)", after).group(1)
    vorticity, divergence, temperature = re.search(r"AVE\s+(\S+)\s+(\S+)\s+(\S+)", after).groups()
    print(f"Step {step}, {len(data)} bytes")
    for name, ours, text in zip(("vorticity", "divergence", "temperature", "log surface pressure"), found,
                                (vorticity, divergence, temperature, pressure)):
        print(f"{name}: {ours!r} from the file, {text} in the log")
        if not math.isclose(ours, float(text), rel_tol=1e-13):
            sys.exit(f"{name} does not match")

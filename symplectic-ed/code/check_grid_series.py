"""Check every stored rational grid against the kernel-verified table.

The trusted arithmetic here is Python's integer arithmetic and Fraction.
This checks the encoded grid values and sums. Regenerate the input by
grid_series.py to independently check the underlying rational functions.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import re
import resource
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
T = 4294967297
MOD = T**26


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check(rank, data):
    tic = time.monotonic()
    module = "MergeThree" if rank == 3 else "MergeFour"
    src = (ROOT / "lean" / "SP03" / (module + ".lean")).read_text()
    names = re.findall(
        rf"theorem g{rank}_(\d+)_(\d+) : test {rank} \1 \2 =\s+(\d+) := by decide \+kernel", src)
    residues = {(int(i), int(j)): int(n) for i, j, n in names}
    n = 32 if rank == 3 else 16
    masks = [7, 11, 13, 14] if rank == 3 else [15]
    axes = [1, 4, 16, 64]
    planes = []
    for m in masks:
        indices = [x for i, x in enumerate(axes) if (m >> i) & 1]
        for bits in range(1 << rank):
            planes.append([(-x if (bits >> (rank-i-1)) & 1 else x) for i, x in enumerate(indices)])
    require(planes == data["planes"], "plane order")
    require(len(names) == len(residues) == n*(n+1)//2, "missing or repeated theorem")
    rows = data["coefficients"]
    require(len(rows) == n*n, "grid count")
    total = [Fraction(0) for _ in range(26)]
    for i in range(n):
        for j in range(n):
            values = rows[n*i+j]
            require(len(values) == 26, "coefficient count")
            require(values == rows[n*j+i], ("reflection", rank, i, j))
            v = 0
            for k in reversed(range(26)):
                x = Fraction(values[k])
                v = (v*T + x.numerator*pow(x.denominator, -1, MOD)) % MOD
                total[k] += x
            require(v == residues[max(i, j), min(i, j)], ("grid reduction", rank, i, j))
    e = 25 if rank == 3 else 21
    require(not any(total[:e]), "uncancelled pole")
    print("rank", rank, "entries compared", n*n, "reflected triangular entries", len(residues))
    print("nonzero coefficients", [(i, str(x)) for i, x in enumerate(total) if x])
    print("seconds", round(time.monotonic()-tic, 3))
    return total[e]


if __name__ == "__main__":
    print(sys.version, platform.platform(), "deterministic integer and rational arithmetic")
    raw = (ROOT / "certificates" / "grid-series.json").read_bytes()
    print("certificate sha256", hashlib.sha256(raw).hexdigest())
    data = json.loads(raw)
    a = check(3, data["3"])
    b = check(4, data["4"])
    require((a, b) == (1056, -3984), "coefficient mismatch")
    print("arithmetic expression", (21008 + 4*a - b)/2)
    print("peak RSS (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

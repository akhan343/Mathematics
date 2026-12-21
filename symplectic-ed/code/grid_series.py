"""Exact rational check of every ordered grid through t^25.

Uses the general joint chart construction via check_merges.  No modular
reduction, interpolation or Lean file is used to generate the certificate.
Run from the project directory with a destination file argument.
"""
from itertools import combinations, product
import json
from pathlib import Path
import platform
import resource
import sys
import time

import flint
import check_merges as ref


def plane_order(rank):
    for subset in combinations(ref.WEIGHTS, rank):
        for signs in product((1, -1), repeat=rank):
            yield tuple(x*s for x, s in zip(subset, signs))


def generate(rank):
    tic = time.monotonic()
    cap = 26
    flint.ctx.cap = cap
    ref.t = ref.Series([0, 1])
    ref.affine.cache_clear()
    ref.tangent.cache_clear()
    charts = {row[0]: row for row in ref.families(4, rank)}
    keys = list(plane_order(rank))
    if set(charts) != set(keys):
        raise ValueError("inconsistent plane inventory")
    rows = []
    for x, y in product(keys, repeat=2):
        s = ref.entry(charts[x], charts[y])
        if s.prec < cap:
            raise ArithmeticError("insufficient exact precision")
        rows.append([str(s[i]) for i in range(cap)])
    print("r", rank, "ordered pairs", len(rows), "seconds", round(time.monotonic()-tic, 3))
    return {"planes": keys, "coefficients": rows}


if __name__ == "__main__":
    print(sys.version, platform.platform(), "python-flint", flint.__version__)
    print("Deterministic coefficients of t^0 through t^25 over Q. No sampling or roots.")
    data = {str(r): generate(r) for r in (3, 4)}
    Path(sys.argv[1]).write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print("peak RSS (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

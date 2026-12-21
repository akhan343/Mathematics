"""Regenerate the four active cells for the two-plane theorem using rationals."""

import json
import resource
import sys
import time
from fractions import Fraction as Q
from pathlib import Path


def inverse(matrix):
    n = len(matrix)
    ext = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
           for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(i for i in range(j, n) if ext[i][j])
        ext[j], ext[k] = ext[k], ext[j]
        ext[j] = [a / ext[j][j] for a in ext[j]]
        for i in range(n):
            if i != j:
                ext[i] = [a - ext[i][j] * b for a, b in zip(ext[i], ext[j], strict=True)]
    return [row[n:] for row in ext]


def conic(k):
    # Intersect 4 x^2 + 2 xy + y^2 = 1 with y = 1 + k x.
    x = Q(-2 - 2 * k, 4 + 2 * k + k * k)
    return 1 / x, 1 / (1 + k * x)


def build():
    pairs = [conic(k) for k in (0, 1, 3, -3)]
    rows = [[b*b, a*a, 2*a*b, 1] for a, b in pairs]
    branches = []
    for s, t in ((Q(1), Q(1)), (Q(2), Q(1, 2))):
        vectors = []
        for a, b in pairs:
            y = (4*b + t*a*s - a*a*b) / (s*b + t*a)
            z, w = (4 - s*y) / a, (y - s) / b
            vectors.append([Q(1), y, z, w])
        inv = inverse([[1, y*y, y, z*w] for _, y, z, w in vectors])
        branches.append({"parameters": [4, 1, s, t], "vectors": vectors, "inverse": inv,
                         "squared_scales": [l+r for l, r in zip(inv[0], inv[1], strict=True)]})
    return {"pairs": pairs, "linear_inverse": inverse(rows), "branches": branches}


def main():
    start = time.monotonic()
    path = Path(__file__).resolve().parents[1] / "certificates" / "four_cells.json"
    doc = json.dumps(build(), indent=2, default=str) + "\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(doc)
    elif sys.argv[1:] or path.read_text() != doc:
        raise SystemExit("Run four_cells.py --write to regenerate the certificate.")
    print("Four-cell table regenerated using rational arithmetic")
    print("Python", sys.version.split()[0], "seconds", time.monotonic() - start,
          "maxrss", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

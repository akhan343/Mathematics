"""Exact check for 96 rank-four residue directions over F_1009^2.

This reads only the 48 quadratic pairs and does not use the discovery programs.
"""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import nmod_mat as Matrix


p = 1009
d = [1, 5, 12, 70, 23, 68, 83, 37]
identity = Matrix([[1, 0], [0, 1]], p)
zero = Matrix(2, 2, p)
D, J = Matrix(16, 16, p), Matrix(16, 16, p)
for i in range(16):
    D[i, i] = d[i//2]
    J[i, (i+8) % 16] = 1 if i < 8 else -1


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def block(rows):
    """Restrict scalars using 2 x 2 multiplication matrices."""
    return Matrix([[a[i, j] for a in row for j in range(2)]
                   for row in rows for i in range(2)], p)


def chart(w):
    """Only Z's first 4 rows are free. Columns indexed by (k,l)."""
    rows = []
    for y in (w, [[-z for z in row[4:]] for row in w]):
        for i, j in combinations(range(8), 2):
            rows.append([y[i][k] if l == j else -y[j][k] if l == i else zero
                         for k in range(4) for l in range(8)])
    for i in range(8):
        for j in range(4):
            rows.append([(1 if i < 4 else -1)*w[(i+4) % 8][k] if l == j
                         else w[i][k] if l == j+4 else zero
                         for k in range(4) for l in range(8)])
    kernel_test = block(rows)
    require(kernel_test.nrows() == 176 and kernel_test.ncols() == 64
            and kernel_test.rank() == 64, "polar obstruction")


def verify(data):
    require(data["weight"] == 2 and len(data["pairs"]) == 48, "header")
    seen = set()
    parts = {}
    for a, b, *cs in data["pairs"]:
        require(len(cs) == 128, "64 quadratic-field coordinates")
        require(pow((b*b-4*a) % p, (p-1)//2, p) == p-1, "irreducible")
        z = Matrix([[0, -a], [1, -b]], p)
        entries = [cs[k]*identity + cs[k+1]*z for k in range(0, 128, 2)]
        require(next(x for x in entries if x != zero) == identity, "normalization")
        require(sum((pow(2, k, p)*x for k, x in enumerate(entries)), zero) == z,
                "separating projection")
        seen.add((a % p, b % p))
        w = [entries[i:i+8] for i in range(0, 64, 8)]
        wt = list(zip(*w))
        require(all(w[i][i] == zero for i in range(8)), "zero diagonal")
        x, y = block(w), block(wt)
        for u, v in ((x, y), (y, x)):
            require((u*J*v).rank() == (u*v).rank() == 0, "null products")
            skew = D*u-v*D
            require((skew*J+J*skew).rank() == 0, "linear orbit")
        require(block([row[:4] for row in w[:4]]).rank() == 8, "chart pivot")
        require(x.rank() == (x*D*x).rank() == 8, "rank-four direction and cubic")
        chart(w)
        chart(wt)
        within = tuple((i,j) for i,j in combinations(range(4),2)
                       if all(w[r][s] == zero for r in [i,i+4] for s in [j,j+4]))
        require(len(within) == 2 and len(set(sum(within, ()))) == 4, "paired support")
        parts[within] = parts.get(within, 0)+2
    require(len(seen) == 48 and sorted(parts.values()) == [32, 32, 32], "separation")
    print("96 distinct lines, rank 4, both chart tests injective, rank(W D W) = 4")
    print("Coordinate bipartitions and counts", parts)


if __name__ == "__main__":
    start = time.monotonic()
    path = Path(__file__).with_name("diagonal96.json")
    payload = path.read_bytes()
    print(platform.platform(), sys.version.split()[0], "python-flint", flint.__version__)
    print("Deterministic, exact F_1009^2 arithmetic, diagonal", d)
    print("sha256", sha256(payload).hexdigest())
    verify(json.loads(payload))
    print("No additional branches or complete direction count claimed.")
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

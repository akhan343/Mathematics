"""Independent rational replay. No imports from the search or a symbolic solver."""

import hashlib
import itertools as it
import json
import resource
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

I = range(4)


def det(matrix):
    ans = Q(0)
    for perm in it.permutations(I):
        term = (-1)**sum(perm[i] > perm[j] for i in I for j in range(i+1, 4))
        for i in I:
            term *= matrix[i][perm[i]]
        ans += term
    return ans


def matrix(values):
    assert len(values) == 4 and all(len(row) == 4 for row in values)
    return [list(map(Q, row)) for row in values]


def invertible(x, y):
    assert det(x) != 0
    assert all(sum(x[i][k]*y[k][j] for k in I) == (i == j) for i in I for j in I)


def pencil(a, b, u, v, s, t):
    return [[u, -s, -a, 0], [-s, v, 0, -b], [-a, 0, 1, -t], [0, -b, -t, 1]]


def check(raw):
    data = json.loads(raw)
    pairs = [tuple(map(Q, r)) for r in data["pairs"]]
    assert pairs == [(Q(-2), Q(1)), (Q(-7, 4), Q(7, 3)),
                     (Q(-19, 8), Q(-19, 5)), (Q(7, 4), Q(-7, 5))]
    invertible([[b**2, a**2, 2*a*b, 1] for a, b in pairs], matrix(data["linear_inverse"]))
    keys = set()
    assert len(data["branches"]) == 2
    for record in data["branches"]:
        u, v, s, t = map(Q, record["parameters"])
        assert u == 4 and v == 1 and s*t == 1 and (u*v-s*s)*(1-t*t) == 0
        vectors = matrix(record["vectors"])
        squares = tuple(map(Q, record["squared_scales"]))
        assert len(squares) == 4 and all(squares)
        for sign in (1, -1):
            params = (u, v, sign*s, sign*t)
            assert det(pencil(1, 1, *params))
            rows = []
            for (a, b), (x, y, z, w) in zip(pairs, vectors, strict=True):
                y, w = sign*y, sign*w
                assert x == 1 and a*b*(s*b+t*a*v)
                m = pencil(a, b, *params)
                assert all(sum(r[i]*(x, y, z, w)[i] for i in I) == 0 for r in m)
                assert det(m) == 0 and det(pencil(b, a, *params)) != 0
                rows.append([x*x, y*y, x*y, z*w])
            inv = matrix(record["inverse"])
            for i in (2, 3):
                inv[i] = [sign*w for w in inv[i]]
            invertible(rows, inv)
            assert [sum(squares[i]*rows[i][j] for i in I) for j in I] == [1, 1, 0, 0]
            # Each nonzero rational square has two distinct complex square roots.
            for mask in it.product((-1, 1), repeat=4):
                keys.add((params, mask))
    assert len(keys) == 64


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    start = time.monotonic()
    raw = (Path(__file__).resolve().parents[1] / "certificates" / "four_cells.json").read_bytes()
    check(raw)
    print("Four-cell replay verified 64 regular normalized seeds per oriented support.")
    print("The generic lower bound and the diagonal completeness proof are in Lean.")
    print("SHA256", hashlib.sha256(raw).hexdigest())
    print("Python", sys.version.split()[0], "seconds", time.monotonic()-start,
          "maxrss", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

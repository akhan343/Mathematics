"""Direct Macaulay verification of CutTen.Check over F_1009.

Recompute from the 64 matrix units and eliminate ALL linear constraints
first. Independent of projective.py and of its intermediate dimensions.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
import json
import math
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import nmod_mat as Matrix

P = 1009
DIAG = [1, 5, 12, 70, 23, 68, 83, 37]
MARKS = [[3, 0], [3, 1]]
J = Matrix(8, 8, P)
U = Matrix(8, 8, P)
for i, d in enumerate(DIAG):
    U[i, i] = d
    J[i, (i+4) % 8] = 1 if i < 4 else -1


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def linear(y):
    a = U.transpose()*y - y.transpose()*U
    return (a*J - J*a.transpose()).entries()


def quad(y):
    b = y.transpose()*y*J
    return (y.transpose()*J*y - b - b.transpose()).entries()


def weight(k):
    i, j = divmod(k, 8)
    return (1 << (i % 4)) ^ (1 << (j % 4)) ^ (((i ^ j) & 4) << 2)


def eliminate():
    cols = []
    for k in range(64):
        y = Matrix(8, 8, P)
        y[k//8, k%8] = 1
        cols.append(linear(y) + linear(y.transpose()) +
                    [y[i, i] for i in range(8)] + [y[i, j] for i, j in MARKS])
    a = Matrix(cols, P).transpose()
    v, n = a.nullspace()
    check(n == 22 and a.rank() == 42 and (a*v).rank() == 0, "linear rank")
    check(v.rank() == n, "independence")
    basis, tags = [], []
    for k in range(n):
        x = [v[r, k] for r in range(64)]
        w, = {weight(i) for i, t in enumerate(x) if t}
        basis.append(Matrix(8, 8, x, P))
        tags.append(w)
    return basis, tags


def words(n, d):
    return combinations_with_replacement(range(n), d)


def multiply(x, y):
    return tuple(sorted(x+y))


def relations(basis, tag):
    def f(z):
        return quad(z)+quad(z.transpose())
    n = len(basis)
    diag = [f(z) for z in basis]
    coeffs = []
    mons = list(words(n, 2))
    for i, j in mons:
        if i == j:
            coeffs.append(diag[i])
        else:
            coeffs.append([v-x-y for v, x, y in zip(f(basis[i]+basis[j]), diag[i], diag[j])])
    a = Matrix(coeffs, P).transpose()
    r, size = a.rref()
    check(size == a.rank(), "quadratic rank")
    out = []
    for i in range(size):
        row = {t: int(r[i, j]) for j, t in enumerate(mons) if r[i, j]}
        w, = {tag(t) for t in row}
        out.append((w, row))
    print("linear nullity", n, "quadratic rank", size)
    return out


def macaulay(rows, tag, n, d, nullity):
    cols = defaultdict(dict)
    causes = defaultdict(list)
    for t in words(n, d):
        block = cols[tag(t)]
        block[t] = len(block)
    for u in words(n, d-2):
        for w, f in rows:
            causes[w ^ tag(u)].append((u, f))
    check(set(causes) <= set(cols), "unknown column character")
    check(sum(map(len, cols.values())) == math.comb(n+d-1, d), "monomial census")
    check(sum(map(len, causes.values())) == len(rows)*math.comb(n+d-3, d-2), "product census")
    total = 0
    v = {}
    for w, idx in sorted(cols.items()):
        a = Matrix(len(causes[w]), len(idx), P)
        for k, (u, f) in enumerate(causes[w]):
            for t, c in f.items():
                a[k, idx[multiply(t, u)]] = c
        rank = a.rank()
        total += rank
        if d == 4 and rank < len(idx):
            b, r = a.nullspace()
            check(r == 1 and rank+1 == len(idx) and not v, "quartic corank")
            col = Matrix([[b[k, 0]] for k in range(len(idx))], P)
            check((a*col).rank() == 0 and col.rank() == 1, "quartic functional")
            v = {t: int(b[k, 0]) for t, k in idx.items() if b[k, 0]}
    print("degree", d, "blocks", len(cols), "rank", total, "corank", nullity,
          "nonzero functional entries", len(v), flush=True)
    check(total + nullity == math.comb(n+d-1, d), "Macaulay rank")
    return v


def last_step(v, n):
    # If h generates the unique quartic line with functional v(h)=1,
    # x_i x_j t gives v(x_j t) x_i h = v(x_i t) x_j h for every cubic t.
    rows = []
    for t in words(n, 3):
        a = [v.get(multiply(t, (k,)), 0) for k in range(n)]
        for i, j in combinations(range(n), 2):
            if a[i] or a[j]:
                r = [0]*n
                r[i], r[j] = a[j], -a[i]
                rows.append(r)
    rank = Matrix(rows, P).rank()
    check(rank == n, "degree five")
    print("degree 5 commutation rank", rank, "of", n, "quotient zero")


def verify(path):
    data = json.loads(Path(path).read_text())
    check(data["prime"] == P and data["diagonal"] == DIAG and data["marks"] == MARKS,
          "CutTen input mismatch")
    check(data["marked"] == [220, 1, 0], "unexpected output")
    basis, weights = eliminate()

    def tag(t):
        w = 0
        for i in t:
            w ^= weights[i]
        return w

    rows = relations(basis, tag)
    n = len(basis)
    macaulay(rows, tag, n, 3, 220)
    v = macaulay(rows, tag, n, 4, 1)
    # A quartic in this ideal is characterized by its pairing with v.
    # Each coordinate expands into at most two variables. Test every term
    # before any cancellation of binomial coefficients.
    required = set()
    for i in range(8):
        for j in range(8):
            support = [k for k, y in enumerate(basis) if y[i, j]]
            required.update(combinations_with_replacement(support, 4))
    check(all(not v.get(t, 0) for t in required), "original fourth powers")
    print("coordinate fourth powers vanish termwise on", len(required), "monomials")
    last_step(v, n)
    print("All 64 fifth powers vanish in the homogeneous quotient. No affine root count.")


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    verify(sys.argv[1])
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


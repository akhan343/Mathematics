"""Generate an exact univariate description of the homogeneous directions at one mark.

Discovery over F_1009 only. Use check_nine.py to verify the description,
the projective upper bound and the two linear tests independently.
"""
import json
from pathlib import Path
import platform
import random
import resource
import sys
import time

import flint
from flint import nmod_mat as M
from check_projective import DIAG, J, P, U, relations
from projective import advance

SEED = 1823804
TARGET = Path(__file__).resolve().parents[1]/"certificates"/"nine.json"


def initial(value):
    d = U*1
    d[3, 0] = value
    marks = [(i, i) for i in range(8)] + [(3, 0)]

    def linear(y, b):
        a = b.transpose()*y - y.transpose()*b
        return (a*J-J*a.transpose()).entries()

    columns = []
    for k in range(64):
        y = M(8, 8, P)
        y[k//8, k%8] = 1
        columns.append(linear(y, d)+linear(y.transpose(), d.transpose())+
                       [y[i, j] for i, j in marks])
    space, n = M(columns, P).transpose().nullspace()
    assert n == 23
    signs = [1, 2, 4, 1]

    def color(k):
        i, j = divmod(k, 8)
        return signs[i%4] ^ signs[j%4] ^ (((i ^ j) & 4) << 2)

    basis, weights = [], []
    for k in range(n):
        c = [space[r, k] for r in range(64)]
        w, = {color(i) for i, z in enumerate(c) if z}
        basis.append(M(8, 8, c, P))
        weights.append(w)

    def tag(t):
        return weights[t[0]] ^ weights[t[1]]

    rows = relations(basis, tag)
    # Multiplication of two linear terms in each character.
    maps, labels = {}, []
    for w in sorted({a ^ b for a in weights for b in weights}):
        ts = [(i, j) for i in range(n) for j in range(i, n) if tag((i, j)) == w]
        pivot = {min(f): f for y, f in rows if y == w}
        free = {}
        for t in ts:
            if t not in pivot:
                free[t] = len(labels)
                labels.append(w)
                maps[t] = maps[t[::-1]] = [(free[t], 1)]
        for t, f in pivot.items():
            assert f[t] == 1
            maps[t] = maps[t[::-1]] = [(free[j], -u) for j, u in f.items() if j != t]
    return basis, weights, labels, maps


def tables(value):
    basis, w, b, maps = initial(value)
    old = w
    dims = [len(w), len(b)]
    for d in range(3, 7):
        old, (b, maps) = b, advance(b, old, maps, w)
        dims.append(len(b))
    print("mark", value, "dimensions through degree 6", dims, flush=True)
    return basis, maps, dims


def combine(c, ops):
    n = ops[0].nrows()
    return sum((int(k)*x for k, x in zip(c, ops)), M(n, n, P))


def candidate():
    basis, maps, dims = tables(7)
    assert dims == [23, 181, 292, 33, 32, 32]
    n = dims[-1]

    def act(k):
        a = M(n, n, P)
        for i in range(n):
            for j, z in maps[k, i]:
                a[i, j] = z
        return a

    rng = random.Random(SEED)
    ops = [act(k) for k in range(len(basis))]
    a = [rng.randrange(P) for _ in ops]
    b = [rng.randrange(P) for _ in ops]
    change = combine(a, ops).inv()
    ops = [x*change for x in ops]
    s = combine(b, ops)
    f = s.charpoly()
    assert f.gcd(f.derivative()).degree() == 0
    powers = [s**i for i in range(n)]
    # Choose a cyclic row. A full reconstruction is checked afterwards.
    while True:
        v = M(1, n, [rng.randrange(P) for _ in range(n)], P)
        k = M([(v*x).entries() for x in powers], P)
        if k.rank() == n:
            break
    to_poly = k.inv()
    points = []
    for i in range(8):
        for j in range(8):
            x = combine([z[i, j] for z in basis], ops)
            c = list(map(int, (v*x*to_poly).entries()))
            assert combine(c, powers) == x
            points.append(c)
    return dict(prime=P, diagonal=DIAG, mark=[3, 0, 7],
                polynomial=list(map(int, f.coeffs())), matrix=points)


if __name__ == "__main__":
    start = time.monotonic()
    print(platform.platform(), sys.version.split()[0], "python-flint", flint.__version__,
          "seed", SEED, "exact F_1009, projective directions only")
    obj = candidate()
    text = json.dumps(obj, separators=(",", ":"))+"\n"
    if "--generate" in sys.argv:
        TARGET.write_text(text)
    if TARGET.read_text() != text:
        raise ValueError("certificate differs")
    if "--control" in sys.argv:
        tables(0)
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

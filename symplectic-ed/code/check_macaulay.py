"""Standalone rank-two minor checker. Requires just the Python standard library.

Build the linear slice, the specified coefficients, and each selected
minor independently of the generator. No floating point enters a test.
"""
import json
import resource
import time
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path

P = 1009
assert all(P % n for n in range(2, 32))
Z = [[0]*4 for _ in range(4)]
J = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]


def determinant(a):
    n = len(a)
    assert all(len(row) == n for row in a)
    det = 1
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j] % P)
        if k != j:
            a[j], a[k] = a[k], a[j]
            det = -det
        det = det*a[j][j] % P
        scale = pow(a[j][j], -1, P)
        row = [(l, a[j][l]*scale % P) for l in range(j+1, n) if a[j][l] % P]
        for x in a[j+1:]:
            v = x[j] % P
            if v:
                for l, c in row:
                    x[l] -= v*c
    return det


def tr(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in tr(b)] for r in a]


def add(a, b, scale=1):
    return [[x+scale*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def slice_check(u, y):
    # A different spanning basis of the isometry Lie algebra.
    syms = [[[0, 0], [0, 1]], [[1, 0], [0, 0]], [[0, 1], [1, 0]]]
    g = [[[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]]
    for a, b in syms:
        g.append([[0, 0]+a, [0, 0]+b, [-v for v in a]+[0, 0], [-v for v in b]+[0, 0]])
    c = [sum(w, []) for v in g for w in (mul(v, u), mul(u, v))]
    det = determinant([row[:8] for row in c])
    print("orbit minor in alternate basis", det)
    assert det != 0 and len(y) == 8
    for i, x in enumerate(y):
        flat = sum(x, [])
        assert len(flat) == 16 and flat[8:] == [int(i == j) for j in range(8)]
        assert all(sum(a*b for a, b in zip(row, flat)) % P == 0 for row in c)


def bilinear(u, x, y, t, v):
    # Nonsymmetric polarization. Add both orders for an off-diagonal term.
    r = mul(mul(tr(add(x, u, -t)), y), J)
    s = mul(mul(add(x, u, -t), tr(y)), J)
    a = add(mul(mul(tr(x), J), y), J, -t*v)
    b = add(mul(mul(x, J), tr(y)), J, -t*v)
    return sum(a+b+add(Z, add(r, tr(r)), -1)+add(Z, add(s, tr(s)), -1), [])


def check(d, part, u, basis, chosen):
    width = len(basis)
    n, expected = {4: (463, 205), 5: (792, 88)}[d]
    cols = list(multisets(range(width), d))
    factors = list(multisets(range(width), d-2))
    rows, sub = part["rows"], part["cols"]
    assert len(rows) == len(set(rows)) == len(sub) == len(set(sub)) == n
    assert all(0 <= i < len(cols) for i in sub)
    assert all(0 <= i < len(chosen)*len(factors) for i in rows)
    coeffs = {k: {} for k in chosen}
    for i, j in product(range(width), repeat=2):
        vals = bilinear(u, basis[i], basis[j], int(i == 0), int(j == 0))
        a = tuple(sorted([i,j]))
        for k in chosen:
            coeffs[k][a] = (coeffs[k].get(a, 0)+vals[k]) % P
    lookup = {cols[k]: l for l, k in enumerate(sub)}
    array = []
    for r in rows:
        w, v = divmod(r, len(chosen))
        row = [0]*n
        for a, c in coeffs[chosen[v]].items():
            j = lookup.get(tuple(sorted(factors[w]+a)))
            if j is not None:
                row[j] = c
        array.append(row)
    det = determinant(array)
    assert det == expected == part["det"]
    print("degree", d, "columns", len(cols), "minor", n, "det", det, "mod", P)


if __name__ == "__main__":
    start = time.perf_counter()
    path = Path(__file__).resolve().parents[1] / "certificates" / "macaulay.json"
    cert = json.loads(path.read_text())
    u, y, q = cert["U"], cert["basis"], cert["quadrics"]
    assert cert["prime"] == P and cert["pivots"] == list(range(8))
    assert len(q) == len(set(q)) == 22 and all(0 <= i < 64 for i in q)
    assert len(u) == 4 and all(len(row) == 4 for row in u)
    assert all(len(x) == 4 and all(len(row) == 4 for row in x) for x in y)
    assert all(type(v) is int for m in [u]+y for row in m for v in row)
    slice_check(u, y)
    check(4, cert["degree4"], u, [Z]+y, q)
    expected = [list(w) for i, w in enumerate(multisets([0, *range(9, 17)], 4))
                if i not in cert["degree4"]["cols"]]
    assert len(expected) == 32 and expected == cert["selectors"]
    print("degree 4 selector rows", len(expected))
    check(5, cert["section5"], u, y, q)
    print("seconds", time.perf_counter()-start, "maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

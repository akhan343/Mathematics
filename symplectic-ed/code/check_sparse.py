"""An exact characteristic-zero quotient at the fixed datum diag(1,2,3,4).

Upper certificate: iterative Macaulay relations spanning the border of a
finite set of monomials. Lower certificate: a commuting cyclic representation.
This test does not infer a generic count from a single rational datum.
"""
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import fmpq_mat, fmpq
import sympy as sp

from sparse import equations, linear_slice, require


def monomials(n, degree):
    return [t for k in range(degree, -1, -1)
            for t in combinations_with_replacement(range(n), k)]


def terms(expr, y):
    return {sum(((i,)*e for i, e in enumerate(v)), ()): fmpq(int(c.p), int(c.q))
            for v, c in sp.Poly(expr, *y, domain=sp.QQ).terms() if c}


def echelon(relations, n, degree):
    mons = monomials(n, degree)
    index = {t: i for i, t in enumerate(mons)}
    multiples = []
    for f in relations:
        if f:
            bound = degree - max(map(len, f))
            # The final step needs only one round of multiplication.
            for v in monomials(n, min(bound, 1) if degree == 5 else bound):
                multiples.append((f, v))
    data = fmpq_mat(len(multiples), len(mons))
    for i, (f, v) in enumerate(multiples):
        for t, c in f.items():
            data[i, index[tuple(sorted(t+v))]] = c
    red, rank = data.rref()
    pivots = {}
    for i in range(rank):
        row = {v: red[i, j] for j, v in enumerate(mons) if red[i, j]}
        pivots[next(iter(row))] = row
    free = [v for v in mons if v not in pivots]
    print("degree", degree, "rows", len(multiples), "columns", len(mons),
          "rank", rank, "free by degree", [sum(len(v) == i for v in free)
                                          for i in range(degree+1)], flush=True)
    return pivots, free


def border_table(rels, n):
    # At degree three recycle newly found lower-degree consequences twice.
    for _ in range(3):
        piv, _ = echelon(rels, n, 3)
        rels = [row for term, row in piv.items() if len(term) < 3]
    piv, free = echelon(rels, n, 4)
    piv, final = echelon(list(piv.values()), n, 5)
    require(free == final and () in free and len(free) == 24, "basis or border")
    size = len(free)
    table = [fmpq_mat(size, size) for _ in range(n)]
    for a, matrix in enumerate(table):
        for col, v in enumerate(free):
            t = tuple(sorted(v+(a,)))
            if t in free:
                matrix[free.index(t), col] = 1
            else:
                row = piv[t]
                require(row[t] == 1, "non-monic pivot")
                for w, c in row.items():
                    if w != t:
                        matrix[free.index(w), col] = -c
    return free, table


def check_table(free, table, generators):
    d = len(free)
    identity = fmpq_mat(d, d)
    for i in range(d):
        identity[i, i] = 1
    zero = fmpq_mat(d, d)
    for i, m in enumerate(table):
        for a in table[:i]:
            require(a*m == m*a, "noncommuting coordinate actions")
    def act(term):
        v = identity
        for i in term:
            v = v*table[i]
        return v
    for i, v in enumerate(free):
        w = act(v)
        for j in range(d):
            require(w[j, free.index(())] == int(i == j), "cyclicity")
    for poly in generators:
        require(sum((act(t)*c for t, c in poly.items()), zero) == zero,
                "polynomial is nonzero on representation")
    print("Checked all commutators, basis columns and", len(generators), "equations.")


def main():
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "sympy", sp.__version__,
          "python-flint", flint.__version__)
    print("Rational arithmetic. No random inputs or individual root claims.")
    u, x, system = equations(2)
    linear, _, _ = linear_slice(2, u, x)
    d = {u[i, i]: i+1 for i in range(4)}
    a, b = sp.linear_eq_to_matrix(linear.xreplace(d), list(x))
    v = next(iter(sp.linsolve((a, b), list(x))))
    sub = {i: j for i, j in zip(x, v) if i != j}
    y = [k for k in x if k not in sub]
    require(len(y) == 8, "orbit codimension")
    def reduce_poly(p):
        return terms(sp.expand(p.xreplace(d).xreplace(sub)), y)
    require(all(not reduce_poly(p) for p in linear), "linear substitution")
    generators = list(map(reduce_poly, system))
    free, table = border_table(generators, len(y))
    check_table(free, table, generators)
    payload = json.dumps(dict(variables=list(map(str, y)), basis=free, diagonal=[1, 2, 3, 4],
                              matrices=[[[str(v) for v in row] for row in a.tolist()]
                                        for a in table]), sort_keys=True, indent=1)+"\n"
    destination = Path(__file__).resolve().parents[1]/"certificates"/"sparse2.json"
    if sys.argv[1:] == ["--generate"]:
        destination.write_text(payload)
    require(destination.read_text() == payload, "stored rational multiplication table")
    print("sha256", hashlib.sha256(payload.encode()).hexdigest())
    print("Fixed diagonal quotient length", len(free))
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()


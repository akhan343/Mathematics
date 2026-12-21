"""Small raw certificate for the single-prime criterion, in symplectic rank one.

This executable example checks polynomial identities in the integers,
then uses only coefficient rows and matrix ranks modulo three.
The Lean proof of the same count uses pointwise identities and simple lifts.
"""

import itertools
import resource
import sys
import time

import flint
import sympy as sp
from flint import nmod_mat

a, b, c, d, t, u, v, w, z = sp.symbols("a b c d t u v w z")
VARS = (a, b, c, d)
X = sp.Matrix([[a, b], [c, d]])
U = sp.Matrix([[u, v], [w, z]])
J = sp.Matrix([[0, 1], [-1, 0]])
SPECIAL = {u: 1, v: 0, w: 0, z: 0}
PRIME = 3


def relations():
    r = (U - X).T * X * J
    f = X.T * J * X - J + r + r.T
    q = [
        2 * (a * d - b * c - t**2),
        2 * ((t * u - a) * a + (t * w - c) * c - (t * v - b) * b - (t * z - d) * d),
        2 * (u * b + w * d - v * a - z * c),
        2 * (u * c + v * d - w * a - z * b),
    ]
    volume = f[0, 1] - f[1, 0]
    balance = f[0, 1] + f[1, 0]
    witnesses = [
        t**2 * volume,
        t**2 * balance,
        -t * (f[0, 0] + f[1, 1]),
        t
        * (
            (a * b + c * d) * balance
            + (d**2 + b**2) * f[1, 1]
            + (a**2 + c**2) * f[0, 0]
            - (u * c + v * d - w * a - z * b) * volume
        ),
    ]
    for poly, expected in zip(q, witnesses, strict=True):
        assert sp.expand(poly.xreplace({x: t * x for x in VARS}) - expected) == 0
    return list(f.subs(SPECIAL)), [poly.subs(SPECIAL).subs(t, 0) for poly in q]


def words(d_bound):
    for exps in itertools.product(range(d_bound + 1), repeat=4):
        if sum(exps) <= d_bound:
            yield sp.prod(v**n for v, n in zip(VARS, exps, strict=True))


def rows(eq, h):
    return [m * f for m in words(h) for f in eq]


def rank(polys):
    # The union retains every column. No truncation by total degree here.
    items = [sp.Poly(f, *VARS, modulus=PRIME).as_dict() for f in polys]
    cols = sorted(set().union(*(s.keys() for s in items)))
    mat = nmod_mat([[int(row.get(c, 0)) for c in cols] for row in items], PRIME)
    return mat.rank()


def increase(base, extra):
    return rank(base + extra) - rank(base)


def main():
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    start = time.monotonic()
    equations, boundary = relations()
    assert increase(rows(boundary, 2), [x**3 for x in VARS]) == 0
    jac = sp.Matrix(equations).jacobian(VARS).det()
    assert increase(rows(equations, 2), [-d * jac - 1]) == 0
    print(
        "Prime test verified four universal identities, all boundary cubes, and Jacobian inverse -d mod 3."
    )
    for h in range(5):
        base = rows(equations, h)
        larger = rows(equations, h + 1)
        for cutoff in range(1, 4):
            left = increase(base, list(words(cutoff + 1)))
            right = increase(larger, list(words(cutoff)))
            if left == right:
                assert left == 4
                print(
                    "Prime test rank 1 datum diag(1,0) modulus 3 d",
                    cutoff,
                    "h",
                    h,
                    "increments",
                    left,
                    right,
                )
                print(
                    "Python",
                    sys.version.split()[0],
                    "SymPy",
                    sp.__version__,
                    "python-flint",
                    flint.__version__,
                    "seconds",
                    time.monotonic() - start,
                    "maxrss",
                    resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                )
                return
    raise RuntimeError("rank test did not stop within the search window")


if __name__ == "__main__":
    main()

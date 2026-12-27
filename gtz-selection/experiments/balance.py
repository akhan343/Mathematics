"""Finite projective classification and exact point tests for rank three.

The classification uses integer determinants. The remaining universal
inequalities are open. See balance.tex for domain and completeness.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations, product


def check(p):
    if not p:
        raise ArithmeticError("projective check failed")


def det(A):
    if not A:
        return 1
    return sum(
        (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in A[1:]])
        for j, x in enumerate(A[0])
        if x
    )


def square(p):
    a, b, c = p
    return [a * a, a * b, a * c, b * b, b * c, c * c]


def interior(A, k):
    rows = [square(A[j]) for j in range(6) if k != j]
    s = [(-1) ** j * det([y[:j] + y[j + 1 :] for y in rows]) for j in range(6)]
    a, b, c, d, e, f = s
    delta = det([[2 * a, b, c], [b, 2 * d, e], [c, e, 2 * f]])
    z = sum(x * y for x, y in zip(square(A[k]), s))
    check(delta * z != 0)
    return delta * z > 0


def count(A):
    check(det(list(map(square, A))) != 0)
    check(all(det(T) for T in combinations(A, 3)))
    return sum(interior(A, k) for k in range(6))


def canon(v):
    a = (v + tuple(-x for x in v)) * 2
    return min(w[j : j + 5] for w in (a, a[::-1]) for j in range(10) if w[j] == 1)


def circle(v, gaps):
    check(len(gaps) == 4 and min(gaps) > 0 and v[0] == 1)
    return [
        [1, t, t * t] if e == 1 else [t * t, -t, 1]
        for e, t in zip(v, accumulate(gaps, initial=0))
    ]


def four():
    reps, exterior = Counter(), Counter()
    idx = {}
    for b in product((-1, 1), repeat=4):
        z = (1,) + b
        A = [[1, j * e, j * j] for j, e in enumerate(z, 1)] + [[0, 1, 0]]
        check(not interior(A, 5))
        exterior[count(A)] += 1
        B = circle(z, [1] * 4) + [[1, 0, 1]]
        check(interior(B, 5))
        c = canon(z)
        check(idx.setdefault(c, count(B)) == count(B))
        reps[c] += 1
    check(exterior == {2: 8, 3: 8})
    table = [
        ("".join("+" if s > 0 else "-" for s in z), reps[z], idx[z])
        for z in sorted(reps)
    ]
    check(table == [("+----", 5, 3), ("+---+", 5, 2), ("+--+-", 5, 3), ("+-+-+", 1, 6)])
    print("Exterior charts by number of inside labels", dict(exterior))
    print("Word, multiplicity, inside labels", table)
    return sorted(reps)


def intervals(terms):
    """Intersection of u>0 with d-u*k<0. None denotes an infinite upper bound."""
    lo, hi = F(0), None
    for d, k in terms:
        if k > 0:
            lo = max(lo, d / k)
        elif k < 0:
            hi = d / k if hi is None else min(hi, d / k)
        elif d >= 0:
            return None
    if hi is not None and lo >= hi:
        return None
    return lo, hi


def inspect(v, gaps, scales, weights, audit=False):
    """Input four gaps, four squared row scales and five weights, all rational."""
    check(len(scales) == 4 and len(weights) == 5)
    gaps, scales, w = [list(map(F, a)) for a in (gaps, scales, weights)]
    s = sum(w)
    check(min(scales + w) > 0 and s < 1)
    ell = [F(1)] + scales
    C = [[x - z, 2 * y, x + z] for x, y, z in circle(v, gaps)]
    tests = {}
    for k in [2, 3]:
        for T in combinations(range(5), k):
            M = [
                [
                    sum(
                        ell[i] * ((i in T) - w[i]) * r[a] * r[b]
                        for i, r in enumerate(C)
                    )
                    for b in range(3)
                ]
                for a in range(3)
            ]
            K = [r[:2] for r in M[:2]]
            d, z = det(M), det(K)
            tests[T] = (d, z, K[0][0] > 0 and z > 0, M)
            if audit:
                for t in (F(-5, 9), F(7, 11)):
                    H = [row[:] for row in M]
                    H[2][2] += t
                    check(det(H) == d + t * z)
    X = intervals((d, z) for T, (d, z, _, _) in tests.items() if len(T) == 3)
    Y = intervals((d, -z) for T, (d, z, _, _) in tests.items() if len(T) == 2)
    if X and Y and (Y[1] is None or s * X[0] < (1 - s) * Y[1]):
        cap = X[1]
        if Y[1] is not None:
            cap = (
                min(cap, (1 - s) * Y[1] / s) if cap is not None else (1 - s) * Y[1] / s
            )
        x = X[0] + 1 if cap is None else (X[0] + cap) / 2
        low = max(Y[0], s * x / (1 - s))
        y = low + 1 if Y[1] is None else (Y[1] + low) / 2
        check(s + x / (x + y) < 1)
        for T, (_, _, _, M) in tests.items():
            H = [row[:] for row in M]
            H[2][2] += -x if len(T) == 3 else y
            check(det(H) < 0)
        return ("all negative", x, y)
    if any(z == 0 for d, z, p, _ in tests.values()):
        return ("singular block",)
    for I, (d, z, p, M) in tests.items():
        if len(I) != 3 or not p:
            continue
        for J, (f, k, q, N) in tests.items():
            if len(J) == 2 and q and s * d * k + (1 - s) * f * z >= 0:
                if audit:
                    H = [[F(0)] * 5 for _ in range(5)]
                    for a, B, ix in ((s, M, (0, 1, 4)), (1 - s, N, (2, 3, 4))):
                        for i, j in product(range(3), repeat=2):
                            H[ix[i]][ix[j]] += a * B[i][j]
                    check(det(H) == s**2 * (1 - s) ** 2 * (s * d * k + (1 - s) * f * z))
                    for r in range(1, 6):
                        check(
                            all(
                                det([[H[i][j] for i in inds] for j in inds]) >= 0
                                for inds in combinations(range(5), r)
                            )
                        )
                return ("joined", I, J)
    return ("no joint test",)


if __name__ == "__main__":
    counts = Counter()
    for v in four():
        for j in range(1, 11):
            a = [1 + (i * j + j * j) % 7 for i in range(4)]
            b = [F(i + j, 2 * j + i) for i in range(4)]
            w = [F(i + j, 16 + 5 * j) for i in range(5)]
            counts[inspect(v, a, b, w, True)[0]] += 1
    check(counts == {"joined": 40})
    print("Exact example checks", dict(counts))

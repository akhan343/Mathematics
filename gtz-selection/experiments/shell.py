"""Spectral comparison at a prescribed exchange distance.

Supply --input JSON (fields A, reference, distance, threshold).
Indices start at zero. Entries and the squared singular-value threshold
are integers or rational strings. The (right-normalized) selection must
strictly exceed the supplied threshold. A failed sufficient test is
inconclusive. No combination enumeration in the selector.
"""

import json
import random
import runpy
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, lcm
from pathlib import Path

base = runpy.run_path(str(Path(__file__).with_name("descent_check.py")))
det, gram = base["det"], base["gram"]


def require(test):
    if not test:
        raise ArithmeticError("Failed exact identity")


def bchoose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def interpolation(n, k):
    if not 0 <= k <= n:
        return (Q(0),) * (n + 1)
    weights = []
    for a in range(n + 1):
        q = [Q(1)]
        for b in range(n + 1):
            if b != a:
                q = [(u - b * v) / (a - b) for u, v in zip([Q(0), *q], [*q, Q(0)])]
        weights.append(q[k])
    return tuple(weights)


def total(A):
    return gram(A, [1] * len(A))


def matrix(A, idx):
    return gram(A, [int(i in idx) for i in range(len(A))])


def add(X, Y, x, y):
    return [[x * a + y * b for a, b in zip(c, d)] for c, d in zip(X, Y)]


def at(A, B, j, L, t):
    """Extract two coefficients at a fixed spectral parameter t."""
    _n, r = len(A), len(A[0])
    h, k = L & B, L - B
    if len(h) < r - j or len(k) < j:
        return Q(0)
    M, N, G = matrix(A, h), matrix(A, k), total(A)
    s = Q(0)
    for a, w in enumerate(interpolation(len(h), r - j)):
        for b, z in enumerate(interpolation(len(k), j)):
            if w and z:
                d = (a + 1) * (b + 1) * t.denominator
                Z = add(M, N, d * a // (a + 1), d * b // (b + 1))
                val = det(add(Z, G, 1, -(t.numerator * d // t.denominator)))
                s += w * z * Q(val * (1 + a) ** len(h) * (1 + b) ** len(k), d**r)
    return s


def coefficients(A, B, j, L, t):
    r = len(A[0])
    values = [at(A, B, j, L, t - i) for i in range(r + 1)]
    return [
        sum(x * y for x, y in zip(values, interpolation(r, k))) for k in range(r + 1)
    ]


def select(A, B, j, t):
    n, r = len(A), len(A[0])
    L = set(range(n))
    if min(coefficients(A, B, j, L, t)) <= 0:
        return None
    while len(L) > r:
        for i in sorted(L):
            if at(A, B, j, L - {i}, t) > 0:
                L.remove(i)
                break
        else:
            raise ArithmeticError("No deletion")
    Z = add(matrix(A, L), total(A), t.denominator, -t.numerator)
    require(all(det([v[:k] for v in Z[:k]]) > 0 for k in range(1, r + 1)))
    require(len(L - B) == j)
    return tuple(sorted(L))


def spectral(A, B):
    # Extract V_a times the squared volume of the unnormalized reference.
    r = len(A[0])
    M, N = matrix(A, B), matrix(A, set(range(len(A))) - B)
    vs = [det(add(M, N, 1, i)) for i in range(r + 1)]
    return [sum(x * y for x, y in zip(vs, interpolation(r, k))) for k in range(r + 1)]


def shells(r, m, V, j):
    # Coefficients in the variable -x.
    output = []
    for l in range(r + 1):
        c = 0
        for d in range(l + 1):
            for e in range(l + 1):
                a = j + d - e
                if 0 <= a <= min(r, m):
                    c += (
                        V[a]
                        * bchoose(a, d)
                        * bchoose(r - a, l - d)
                        * bchoose(m - a + d, e)
                        * bchoose(a + l - d, l - e)
                    )
        output.append(c)
    return output


def audit(A, stats):
    n, r = len(A), len(A[0])
    B = set(range(r))
    V = spectral(A, B)
    by = Counter()
    # Independent expansion of the shell polynomials by direct minors.
    volume = Counter()
    G = total(A)
    for S in combinations(range(n), r):
        j = len(set(S) - B)
        volume[j] += det([A[i] for i in S]) ** 2
        M = total([A[i] for i in S])
        for x in range(r + 1):
            by[j, x] += det(add(M, G, 1, x))
        stats["sets"] += 1
    require(V == [volume[i] for i in range(r + 1)])
    for j in range(min(r, n - r) + 1):
        c = shells(r, n - r, V, j)
        require(
            all(
                by[j, x] == sum(v * x**i for i, v in enumerate(c)) for x in range(r + 1)
            )
        )
        L = set(range(n))
        require(c == coefficients(A, B, j, L, Q(0)))
        for t in (Q(1, n), Q(1, 10000)):
            result = select(A, B, j, t)
            want = all(
                sum(c[i] * comb(i, k) * (-t) ** (i - k) for i in range(k, r + 1)) > 0
                for k in range(r + 1)
            )
            require(want == (result is not None))
            stats["selected" if want else "inconclusive"] += 1
        stats["shells"] += 1


def tests():
    A = [[6, 0, 0], [0, 6, 0], [0, 0, 6], [5, 5, 5], [5, 5, 5], [1, -5, -5]]
    stats = Counter()
    audit(A, stats)
    B = set(range(3))
    V = spectral(A, B)
    print("At the six-row optimum by volume", V)
    for j in range(4):
        print(j, shells(3, 3, V, j), select(A, B, j, Q(1, 6)))
    rng = random.Random(559818)
    for r in range(1, 6):
        for m in range(1, 6):
            A = [[rng.randrange(-5, 6) for _ in range(r)] for _ in range(r + m)]
            if m % 2 == 0:
                A[0] = A[1]
            audit(A, stats)
    print("Exact comparisons", sorted(stats.items()))

    def partial(x, n):
        return sum((-x) ** i / factorial(i) ** 2 for i in range(n + 1))

    require(partial(Q(14457, 10000), 9) > 0 and partial(Q(14458, 10000), 10) < 0)
    print("First positive root strictly between 1.4457 and 1.4458")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--input", type=Path)
    args = cli.parse_args()
    if args.input is None:
        tests()
    else:
        obj = json.loads(args.input.read_text())
        A = [[Q(v) for v in row] for row in obj["A"]]
        d = lcm(*(v.denominator for row in A for v in row))
        A = [[int(d * v) for v in row] for row in A]
        B = set(obj["reference"])
        r = len(A[0])
        j = obj["distance"]
        t = Q(obj["threshold"])
        require(0 < r < len(A) and all(len(row) == r for row in A))
        require(len(B) == r and B <= set(range(len(A))) and det(total(A)) > 0)
        require(0 <= j <= min(r, len(A) - r) and t >= 0)
        c = shells(r, len(A) - r, spectral(A, B), j)
        print("Coefficients in -x", list(map(str, c)))
        result = select(A, B, j, t)
        print("Inconclusive" if result is None else result)

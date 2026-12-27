"""Exact rational checks of the two equal-row-length reductions.

A scaled projection is stored before division by square roots. Thus
a principal test at t is the PSD test for P_S - t diag(counts_S).
No array of floating-point row vectors is constructed.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm, prod


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def multiply(a, b):
    cols = transpose(b)
    return [
        [sum(x * y for x, y in zip(row, col, strict=True)) for col in cols] for row in a
    ]


def inverse(a):
    n = len(a)
    b = [[Q(x) for x in row] + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for k in range(n):
        h = next(i for i in range(k, n) if b[i][k])
        b[k], b[h] = b[h], b[k]
        b[k] = [v / b[k][k] for v in b[k]]
        for i in range(n):
            if i != k:
                b[i] = [v - b[i][k] * w for v, w in zip(b[i], b[k], strict=True)]
    return [row[n:] for row in b]


def psd(a):
    if not a:
        return True
    d = a[0][0]
    if d < 0 or (not d and any(a[0])):
        return False
    return psd(
        [
            [a[i][j] - (a[i][0] * a[0][j] / d if d else 0) for j in range(1, len(a))]
            for i in range(1, len(a))
        ]
    )


def floor(p, s, t, counts):
    # Labels can repeat. The shift acts on positions, not on label pairs.
    return psd(
        [
            [p[i][j] - (t * counts[i] if h == l else 0) for l, j in enumerate(s)]
            for h, i in enumerate(s)
        ]
    )


def projected(a):
    gram = multiply(transpose(a), a)
    return multiply(multiply(a, inverse(gram)), transpose(a))


def duplicate(p, d):
    return [[v / d for v in row for _ in range(d)] for row in p for _ in range(d)]


def complement(p):
    return [[(i == j) - v for j, v in enumerate(row)] for i, row in enumerate(p)]


def check_proj(p, rank):
    assert transpose(p) == p and multiply(p, p) == p
    assert sum(row[i] for i, row in enumerate(p)) == rank


def test(a, d, expand=False):
    p = projected(a)
    n, r = len(p), len(a[0])
    check_proj(p, r)
    thin = duplicate(p, d)
    check_proj(thin, r)
    v = complement(thin)
    k = d * n - r
    check_proj(v, k)
    diag = [row[i] for i, row in enumerate(v)]
    L = lcm(*(x.denominator for x in diag))
    counts = [int(L * x) for x in diag]
    assert min(counts) >= L * (1 - Q(1, d)) > 0
    N = sum(counts)
    assert N == L * k
    assert all(v[i][i] / c == Q(k, N) for i, c in enumerate(counts))
    # The Gram matrix before row scaling is obtained by duplicating
    # rows and columns. In the idempotence identity the counts cancel.
    copies = [i for i, c in enumerate(counts) for _ in range(c)]
    if expand:
        assert all(
            sum(v[i][j] * v[j][h] / counts[j] for j in copies) == v[i][h]
            for i in range(d * n)
            for h in range(d * n)
        )
    with_distinct = 0
    passing = 0
    labels = set(range(d * n))
    # A selected set with repeated labels is singular. Otherwise its
    # principal test depends only on the set of source labels.
    for s in combinations(range(d * n), k):
        mult = prod(counts[i] for i in s)
        with_distinct += mult
        t = tuple(sorted(labels.difference(s)))
        original = tuple(i // d for i in t)
        for threshold in {Q(1, N), Q(1, N - 1), Q(2, N), Q(1, 2 * N)}:
            win = floor(v, s, threshold, counts)
            x = threshold * min(counts)
            assert floor(v, s, x, [1] * len(v)) == floor(thin, t, x, [1] * len(v))
            assert floor(thin, t, x, [1] * len(v)) == floor(p, original, d * x, [1] * n)
            if win:
                assert len(set(original)) == r
                assert floor(p, original, d * x, [1] * n)
                if threshold == Q(1, N):
                    passing += mult
    if expand:
        brute = 0
        for s in combinations(range(N), k):
            types = tuple(copies[i] for i in s)
            brute += floor(v, types, Q(1, N), counts)
        assert brute == passing
    assert 0 < passing <= with_distinct <= comb(N, k)
    print(
        f"{n}x{r}, d={d}, L={L}: {N}x{k}, {passing}/{comb(N, k)} passing, "
        f"{comb(N, k) - with_distinct} repeated-label singular"
    )


def pairs(a, d):
    p = projected(a)
    n, j = len(p), len(a[0])
    m = n * d
    assert all(p[i][i] == Q(j, n) for i in range(n))
    y = duplicate(complement(duplicate(p, d)), 2)
    check_proj(y, m - j)
    assert all(y[i][i] == Q(m - j, 2 * m) for i in range(2 * m))
    passed = 0
    for s in combinations(range(2 * m), m - j):
        labels = {i // 2 for i in s}
        for x in {Q(1, 2 * m), Q(1, 2 * m + 1), Q(1, 2 * m - 1)}:
            test0 = floor(y, s, x, [1] * (2 * m))
            if len(labels) != m - j:
                assert not test0
            else:
                t = tuple(i // d for i in range(m) if i not in labels)
                assert test0 == floor(p, t, 2 * d * x, [1] * n)
            if x == Q(1, 2 * m):
                passed += test0
    assert passed
    print(f"Paired {2 * m}x{m - j}, {passed}/{comb(2 * m, m - j)} passing")


def main():
    test([[1], [0]], 2, True)
    test([[1], [2]], 2, True)
    test([[1, 0], [0, 1], [1, 0]], 2, True)
    test([[1, 0], [0, 1], [1, 1]], 3)
    test([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 2]], 2)
    pairs([[1], [1]], 2)
    pairs([[1, 0], [0, 1], [-1, -1]], 2)
    pairs([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]], 2)


if __name__ == "__main__":
    main()

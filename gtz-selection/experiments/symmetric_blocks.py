"""Finite audits of block reduction. Standard library, integer arithmetic.

Take A=A0/sqrt(L), B=B0/sqrt(L), and clear denominators before
testing positive semidefiniteness. The mean-space coordinates below
are the unnormalized common inputs, avoiding square roots of counts.
"""

from collections import Counter
from itertools import combinations
from functools import lru_cache


def positive_semidefinite(h):
    # An exact symmetric elimination. When a zero pivot occurs, only
    # a zero row can possibly pass that test.
    while h:
        c = h[0][0]
        if c < 0 or (c == 0 and any(h[0])):
            return False
        if not c:
            h = [r[1:] for r in h[1:]]
        else:
            h = [
                [c * x - v * r[0] for x, v in zip(r[1:], h[0][1:], strict=True)]
                for r in h[1:]
            ]
    return True


def slack(f, weights, d, t, denominator):
    n = len(weights)
    return positive_semidefinite(
        [
            [
                2 * d * t * sum(mult * row[i] * row[j] for row, mult in f)
                - (denominator * weights[i] if i == j else 0)
                for j in range(n)
            ]
            for i in range(n)
        ]
    )


def run(a, b, den, t):
    d = len(a[0])
    assert len(a) == len(b) == 2 * d
    for q in a, b:
        for i in range(d):
            for j in range(d):
                assert sum(r[i] * r[j] for r in q) == den * (i == j)
    f = [
        [t * (i == j) * a[h][l] + b[h][l] - a[h][l] for j in range(t) for l in range(d)]
        for i in range(t)
        for h in range(2 * d)
    ]
    scale = t * t * den
    assert all(2 * sum(x * x for x in r) == scale for r in f)
    assert all(
        sum(r[i] * r[j] for r in f) == scale * (i == j)
        for i in range(t * d)
        for j in range(t * d)
    )

    @lru_cache(None)
    def by_type(profile):
        assert sum(m for _, m in profile) == t
        assert sum(m * len(s) for s, m in profile) == d * t
        deficit = sum(m * max(0, d - len(s)) for s, m in profile)
        if deficit > d:
            return False
        if any(
            m > 1 and not slack([(a[h], 1) for h in s], [1] * d, d, t, den)
            for s, m in profile
        ):
            return False
        weights = [m for _, m in profile for _ in range(d)]
        # Recompute outputs for vectors constant within each selected type.
        rows = []
        for i, (s, m) in enumerate(profile):
            for h in s:
                row = [
                    (t * (i == j) - count) * a[h][l] + count * b[h][l]
                    for j, (_, count) in enumerate(profile)
                    for l in range(d)
                ]
                rows.append((row, m))
        return slack(rows, weights, d, t, scale)

    yes = no = 0
    for selected in combinations(range(2 * d * t), d * t):
        sets = [
            tuple(i % (2 * d) for i in selected if i // (2 * d) == j) for j in range(t)
        ]
        profile = tuple(sorted(Counter(sets).items()))
        direct = slack([(f[i], 1) for i in selected], [1] * (t * d), d, t, scale)
        assert direct == by_type(profile)
        yes += direct
        no += not direct
    assert yes
    print(
        "rank per block",
        d,
        "blocks",
        t,
        "denominator",
        den,
        "profiles",
        by_type.cache_info().currsize,
        "passed",
        yes,
        "failed",
        no,
    )


def check_rounding():
    # The active counts are given in units of 1/5. Test the accumulated
    # square-root error by the rational majorant |m-m'|^2 / m.
    from fractions import Fraction
    from itertools import product

    for d in range(2, 9):
        h = 512 * d**3 * 4**d
        checks = 0
        for v in product(range(5), repeat=6):
            if sum(v) % 5:
                continue
            m = [h + Fraction(x, 5) for x in v]
            k = sum(v) // 5
            rounded = [
                h + int(j in sorted(range(6), key=lambda i: -v[i])[:k])
                for j in range(6)
            ]
            assert sum(m) == sum(rounded)
            error = sum((x - y) ** 2 / x for x, y in zip(m, rounded, strict=True))
            assert 16 * error * (2 * d) * (4 * d) ** 2 <= 1
            checks += 1
        print("d", d, "count threshold", h, "rounding cases", checks)


if __name__ == "__main__":
    run([[1, 0], [1, 0], [0, 1], [0, 1]], [[1, 0], [0, 1], [1, 0], [0, -1]], 2, 3)
    run([[3, 4], [-4, 3], [5, 0], [0, 5]], [[0, -5], [5, 0], [-3, 4], [4, 3]], 50, 4)
    # Different row lengths on the two local modes, with constant
    # lengths in the resulting three-block frame.
    run([[2, 1], [-1, 2], [3, 2], [-2, 3]], [[4, 1], [-1, 4], [1, 0], [0, 1]], 18, 3)
    check_rounding()

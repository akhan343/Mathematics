"""All 19 tests of the rational equality example. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations, permutations


def determinant(rows):
    from math import prod

    n = len(rows)
    return sum(
        (-1) ** sum(p[j] > p[i] for i in range(n) for j in range(i))
        * prod(rows[i][p[i]] for i in range(n))
        for p in permutations(range(n))
    )


def main():
    x = ((2, 0), (2, 0), (0, 2))
    weights = (Q(1, 8), Q(1, 8), Q(1, 4))
    assert 2 * sum(weights) == 1
    for i in range(2):
        for j in range(2):
            assert sum(w * r[i] * r[j] for r, w in zip(x, weights)) == int(i == j)
    total = equal = 0
    for size in range(3):
        choices = list(combinations(range(3), size))
        for I in choices:
            for J in choices:
                a = [[x[h][r] for h in I] + [-Q(3, 2)] * 2 for r in range(2)]
                a += [[0] * size + list(x[h]) for h in J]
                n = len(a)
                h = [
                    [sum(v[i] * v[j] for v in a) - int(i == j) for j in range(n)]
                    for i in range(n)
                ]
                ok = all(
                    determinant([[h[i][j] for j in s] for i in s]) >= 0
                    for k in range(1, n + 1)
                    for s in combinations(range(n), k)
                )
                assert ok == (determinant(a) != 0)
                assert not ok or determinant(h) == 0
                print(I, J, "floor exactly 1" if ok else "singular")
                total += 1
                equal += ok
    assert total == 19 and equal == 13
    print("19 tested, 13 exact ties at one, 6 singular.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

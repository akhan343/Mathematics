"""Exact, independent positivity check for the adaptive pivot inequality.

The cleared polynomial has coordinate degrees bounded by (5, 4, 4).
For the product in L, clearing the two local denominator pairs leaves
degrees (2, 3, 0) and (2, 0, 2), then one affine factor remains.
For J each denominator cancellation replaces one affine factor by a
quadratic, and the multiplier adds at most one power of z.

On each box interpolate directly in the tensor-product Bernstein basis.
The exact coefficients determine the polynomial by uniqueness on a
unisolvent grid. Since the basis is nonnegative and sums to one, the
least coefficient bounds the polynomial from below throughout the box.
All denominators in the original expression are positive on the box.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

DEGREES = (5, 4, 4)
DOMAIN = ((Q("0.2"), Q("0.231")), (Q("0.03"), Q("0.3")), (Q("0.03"), Q("0.3")))
INDICES = tuple(product(*(range(d + 1) for d in DEGREES)))


@lru_cache(maxsize=None)
def polynomial(z, t, ell):
    base, left = Q("0.2"), Q("0.03")
    delta = z - base
    mean = (4 * base - t - ell) / 4

    def envelope(u):
        return 2 * u * (1 - u) / (z + 3 * u)

    def factor(u):
        return (2 * z + 3 * (left + u)) / (base + 2 * (left + u))

    gap = envelope(t) + envelope(ell) + 4 * envelope(mean) - 11 * base
    r = t + factor(t) * envelope(t)
    ratio = 1 + factor(ell) * 2 * (1 - ell) / (z + 3 * ell)
    p = t + envelope(t)
    lhs = (1 - delta - r) * (1 - delta * (1 + ratio) / 2) - delta * ratio * p
    denominator = 4 * (z + 3 * mean)
    for u in (t, ell):
        denominator *= (z + 3 * u) * (base + 2 * (left + u))
    return denominator * (lhs - (11 * z - Q("0.8")) * gap)


@lru_cache(maxsize=None)
def inverse(degree):
    """Invert the Bernstein evaluation matrix at equally spaced nodes."""
    n = degree + 1
    rows = []
    for i in range(n):
        x = Q(i, degree)
        rows.append([comb(degree, j) * x**j * (1 - x)**(degree - j)
                     for j in range(n)] + [Q(i == j) for j in range(n)])
    for j in range(n):
        pivot = rows[j][j]
        rows[j] = [a / pivot for a in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [a - rows[i][j] * b for a, b in zip(rows[i], rows[j])]
    if any(rows[i][j] != (i == j) for i in range(n) for j in range(n)):
        raise ArithmeticError("Elimination failed")
    return [row[n:] for row in rows]


def minimum(box):
    grid = [[a + (b - a) * Q(i, d) for i in range(d + 1)]
            for (a, b), d in zip(box, DEGREES)]
    data = {index: polynomial(*(g[i] for g, i in zip(grid, index))) for index in INDICES}
    for axis, d in enumerate(DEGREES):
        inv = inverse(d)
        data = {key: sum(c * data[key[:axis] + (j,) + key[axis + 1:]]
                         for j, c in enumerate(inv[key[axis]]))
                for key in INDICES}
    return min(data.values())


def verify(box=DOMAIN, depth=0):
    lower = minimum(box)
    if lower > 0:
        return 1, lower
    if depth >= 24:
        raise ArithmeticError(f"Positivity unproved on {box}")
    axis = (1, 2, 0)[depth % 3]
    a, b = box[axis]
    mid = (a + b) / 2
    children = [verify(box[:axis] + (piece,) + box[axis + 1:], depth + 1)
                for piece in ((a, mid), (mid, b))]
    return sum(n for n, _ in children), min(v for _, v in children)


if __name__ == '__main__':
    leaves, bound = verify()
    print(f"degrees={DEGREES} certified_boxes={leaves} coefficients={leaves * len(INDICES)}")
    print(f"lower_bound={bound} > 0")

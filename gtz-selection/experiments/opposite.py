"""Integer check of the missing-edge pentad and the angle test in opposite.tex.

No numerical search, library solvers or input files. The final implication
of the angle calculation has a separate real-arithmetic proof in Lean.
"""

from collections import Counter
from itertools import combinations, permutations, product


def check(p):
    if not p:
        raise ArithmeticError("opposite-label test failed")


def pentad():
    # The included five points are 0..4 (pivot 4, missing pair 01).
    # Non-pivot products are t_k t_l + b for 01 and t_k t_l - 1 otherwise.
    out = Counter()
    for p in permutations(range(4)):
        word = (5, 4) + p
        sign = (-1) ** sum(i > j for i, j in combinations(word, 2))
        for m in range(8):
            ex = [p[0], p[-1]]
            c = sign
            for i, (r, s) in enumerate(zip(p, p[1:])):
                if m >> i & 1:
                    ex.extend((r, s))
                elif {r, s} == {0, 1}:
                    ex.append(4)  # variable b
                else:
                    c = -c
            out[tuple(sorted(ex))] += c
    target = Counter(
        {
            (i, j) + extra: 2 * (-1) ** (i + j)
            for i, j, extra in product((0, 1), (2, 3), ((), (4,)))
        }
    )
    check(out == target)
    print("Pentad identity verified on both cycle orientations.")


def vectors(x, y, c=1):
    return tuple(a + c * b for a, b in zip(x, y))


def neg(v):
    return tuple(-x for x in v)


def primitive(v):
    from math import gcd

    g = gcd(*v) or 1
    return tuple(x // g for x in v)


def impossible(equal, positive):
    # Eliminate exact equalities by positive scaling and subtraction.
    while equal:
        r = equal.pop()
        j = next((i for i, x in enumerate(r) if x), None)
        if j is None:
            continue
        if r[j] < 0:
            r = neg(r)

        def reduce(x):
            return primitive(tuple(r[j] * a - x[j] * b for a, b in zip(x, r)))

        equal = list(map(reduce, equal))
        positive = list(map(reduce, positive))
    # Look for a short positive combination yielding zero.
    z = (0,) * 9
    if z in positive:
        return 1
    S = set(positive)

    def cancels(v):
        return neg(primitive(v)) in S

    if any(cancels(v) for v in S):
        return 2
    combos = {primitive(vectors(p, q)) for p, q in combinations(S, 2)}
    if any(cancels(v) for v in combos):
        return 3
    if any(neg(v) in combos for v in combos):
        return 4
    raise ArithmeticError("no short contradiction", S)


def angles():
    class V(tuple):
        def __neg__(self):
            return V(neg(self))

        def __add__(self, w):
            return V(vectors(self, w))

        def __sub__(self, w):
            return self + (-w)

        def __rmul__(self, t):
            return V(t * x for x in self)

    a, b, d, e, f, g, h, i, r = L = [V(int(j == k) for k in range(9)) for j in range(9)]
    C = Counter()
    for u, v, sign, x, y, p, q, t, z in product((-1, 1), repeat=9):
        # Signs u,v,sign are those of a-b, d+e, d-e.
        # A negative pentad product would determine the sign of f+g.
        equal = [
            a + d - x * (f + h),
            b + e - y * (g + i),
            a + e + p * (f - i) - 2 * q * r,
            b + d + t * (g - h) - 2 * z * r,
        ]
        pos = [r + s * k for s in (-1, 1) for k in L[:8]]
        pos.extend(
            [
                u * (a - b - f + g),
                u * (f - g),
                v * (h + i - d - e),
                v * (d + e),
                sign * (d - e),
                -(u * v * sign) * (f + g),
            ]
        )
        C[impossible(equal, pos)] += 1
    check(sum(C.values()) == 512)
    print("Angle sign branches by number of inequalities", dict(sorted(C.items())))


if __name__ == "__main__":
    pentad()
    angles()

"""Check the higher-rank recurrence and the local exchange example exactly.

The rank-three theorem itself is proved separately in Lean.
This arithmetic check only propagates its mass and verifies rounding.
"""
from fractions import Fraction as Q
from itertools import combinations


def check(condition):
    if not condition:
        raise ArithmeticError("incorrect rational inequality")


def costs():
    rows = [(3, "0.8", "1.118034"),
            (4, "0.5619729", "1.333959"),
            (5, "0.3722734", "1.638963"),
            (6, "0.2368035", "2.054973")]
    for d, mass, constant in rows:
        s = Q(mass)
        margin = s * Q(constant)**2 - 1
        check(margin >= 0)
        if d > 3:
            m = d * (d + 1) // 2
            gap = d * (b - s + d * s / m) - s * (b - s + d - 1 + s / m)
            check(0 < s < b <= 1 and gap >= 0)
            print(f"step to {d} has slack {gap}")
        print(f"rank {d} mass {s} coefficient {constant} rounding slack {margin}")
        b = s


def exchange():
    a = [(1, 0), (0, 1), (2, 2), (2, -1)]

    def gram(selected, i, j):
        return sum(a[k][i] * a[k][j] for k in selected)

    def gap(selected, factor):
        x, y, z = (factor * gram(selected, i, j) - gram(range(4), i, j)
                   for i, j in [(0, 0), (0, 1), (1, 1)])
        return x, z, x * z - y * y

    for selected in combinations(range(4), 2):
        if selected in [(0, 1), (2, 3)]:
            factor = 10 if selected == (0, 1) else Q(5, 4)
            x, z, det = gap(selected, factor)
            check(x >= 0 and z >= 0 and det == 0)
            print(f"{selected} squared inverse norm {factor}")
        else:
            det = gap(selected, 10)[2]
            check(det < 0)
            print(f"{selected} shifted determinant {det}")


if __name__ == "__main__":
    costs()
    exchange()

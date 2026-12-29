#!/usr/bin/env python3
"""Independent exact replay of two-prime certificates. Python 3.10 or newer.

Run from the project root with python3 pairs/check.py pairs/*.json.
Every acceptance test uses integers or rational arithmetic. Printed maxima
are rounded upward. The checker enumerates the Paley relations directly
and does not need precomputed intersection numbers, search code or Lean.

For a scalar parameter t, the unit factor (1+it)/(1-it) has first and
second derivative norms at most 2 and 4, respectively. A single anchor
product along directions with row 1-norm <= M therefore has second
derivative norm <= (4+8+4) M^2 in the sup norm. There are 2d products.
On the closed radius-r ball the map x -> x - F(x) has Lipschitz bound
    ||DF(0)-I||_inf + 32 d M^2 r.
We check this is at most 1/2 and ||F(0)||_inf <= r/2, in addition to
the entrywise bounds of FR09/TwoSystem.lean. The contraction has a fixed
point, hence a zero of F. Reflection and independent square scalings in
the two fields cover the omitted shifts.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import isqrt
from pathlib import Path


SHIFTS = (1, 3, 4, 5)
RADIUS = Fraction(1, 10**18)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON field")
    return obj


def parse(path):
    data = json.loads(path.read_text(encoding="utf8"), object_pairs_hook=unique_object)
    require(type(data) is dict and set(data) == {
        "m", "n", "D", "E", "ar", "ai", "br", "bi", "A", "B"
    }, "unexpected JSON structure")
    for key in ("m", "n", "D", "E"):
        require(type(data[key]) is int and data[key] >= int(key in ("D", "E")),
                f"invalid {key}")

    def vector(row, n):
        return type(row) is list and len(row) == n and all(type(x) is int for x in row)

    for key in ("ar", "ai", "br", "bi"):
        require(vector(data[key], 9), f"{key} must be a list of nine integers")
    for key in ("A", "B"):
        rows = data[key]
        require(type(rows) is list and len(rows) == 9 and all(vector(row, 8) for row in rows),
                f"{key} must be a 9 by 8 integer array")
    return data


def opposite(label):
    a, b = divmod(label, 3)
    return 3*((-a) % 3) + (-b) % 3


def anchors(data):
    d2 = data["D"]**2
    A, B = data["A"], data["B"]
    M = 0
    for i in range(9):
        j = opposite(i)
        x, y = data["ar"][i], data["ai"][i]
        require(x*x + y*y == (0 if i == 0 else d2), f"bad a norm at {i}")
        require((x, -y) == (data["ar"][j], data["ai"][j]), f"bad a reflection at {i}")
        require(data["br"][i]**2 + data["bi"][i]**2 == d2, f"bad b norm at {i}")
        require(A[j] == [-c for c in A[i]], f"bad direction reflection at {i}")
        for row in (A[i], B[i]):
            require(max(map(abs, row)) <= 100*data["E"], f"oversized direction at {i}")
            M = max(M, sum(map(abs, row)))
    return Fraction(M, data["E"])


def paley_pairs(p):
    """For each t return all (rel(x,z),rel(y,z)) pairs, z in F_p.

    Choose y=0 and x=0,1,-1. The residue class of x-y labels the shift.
    Every pair with the same shift class is an affine translate and a
    nonzero square multiple, preserving both labels.
    """
    require(p >= 3 and p % 4 == 3 and all(p % k for k in range(2, isqrt(p)+1)),
            f"{p} must be prime and 3 modulo 4")
    squares = {x*x % p for x in range(1,p)}
    relation = [0] + [1 if x in squares else 2 for x in range(1,p)]
    require(relation[1] == 1 and relation[-1] == 2, "bad representatives")
    return [[(relation[(x-z) % p], relation[-z]) for z in range(p)]
            for x in (0, 1, -1)]


def weighted_pairs(P, Q, t):
    # Enumerate every vertex in F_p x F_q, without using a count formula.
    u, v = divmod(t, 3)
    return Counter((3*a+c, 3*b+d) for (a,b),(c,d) in product(P[u], Q[v]))


def equations(data, P, Q):
    # F and J are integer numerators over D^2 and D^2 E respectively.
    F = [0]*8
    J = [[0]*8 for _ in range(8)]
    for i, shift in enumerate(SHIFTS):
        pairs = weighted_pairs(P, Q, shift)
        reverse = weighted_pairs(P, Q, opposite(shift))
        require(reverse == Counter({(y,x): n for (x,y),n in pairs.items()}),
                f"bad reflected intersection counts at {shift}")
        r = 2*i
        for (x,y), weight in pairs.items():
            for key in ("a", "b"):
                re, im, direction = data[key+"r"], data[key+"i"], data[key.upper()]
                # Weighted anchor times the conjugate of the second anchor.
                u = weight*(re[x]*re[y] + im[x]*im[y])
                v = weight*(im[x]*re[y] - re[x]*im[y])
                F[r] += u
                F[r+1] += v
                # The first derivative multiplies this product by 2i times
                # the difference of the two direction coefficients over E.
                for l in range(8):
                    scale = 2*(direction[x][l] - direction[y][l])
                    J[r][l] -= scale*v
                    J[r+1][l] += scale*u
    return F, J


def check(path):
    data = parse(path)
    p, q = 4*data["m"]+3, 4*data["n"]+3
    dimension = p*q
    require(dimension <= 1_000_000, "outside the dimension bound in TwoAnalysis.lean")
    require(path.stem == str(dimension), "file name must match factor product")
    M = anchors(data)
    F, J = equations(data, paley_pairs(p), paley_pairs(q))
    df = data["D"]**2
    dj = df * data["E"]
    for i in range(8):
        require(abs(F[i])*10**21 <= df, f"residual criterion failed at row {i}")
        J[i][i] -= dj
        for l, value in enumerate(J[i]):
            require(abs(value)*10**4 <= dj, f"Jacobian criterion failed at ({i},{l})")
    residual = Fraction(max(map(abs, F)), df)
    defect = Fraction(max(abs(x) for row in J for x in row), dj)
    inf_norm = Fraction(max(sum(map(abs, row)) for row in J), dj)
    lipschitz = inf_norm + 32*dimension*M*M*RADIUS
    require(2*residual <= RADIUS and 2*lipschitz <= 1, "contraction criterion failed")
    return dimension, (residual, defect, inf_norm, lipschitz)


def upper(x):
    """Upper bound with eight significant digits, using integer ceilings."""
    if not x:
        return "0"
    num, den = x.numerator, x.denominator
    exponent = 0
    while num < den:
        exponent -= 1
        num *= 10
    digits = str((num*10**7 + den-1)//den)
    if len(digits) > 8:
        digits = digits[:-1]
        exponent += 1
    return f"{digits[0]}.{digits[1:]}e{exponent:+d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    reports = {}
    print("dimension,residual_upper,jac_entry_defect_upper,jac_inf_defect_upper,lipschitz_upper")
    for path in args.files:
        try:
            d, bounds = check(path)
            require(d not in reports, "duplicate dimension")
        except (ValueError, OSError) as exc:
            parser.error(f"{path}: {exc}")
        reports[d] = bounds
        print(d, *(upper(x) for x in bounds), sep=",")
    print(f"# verified {len(reports)} dimensions at radius 1e-18")
    for i, label in enumerate(("residual", "entrywise Jacobian defect",
                               "infinity-norm Jacobian defect", "Lipschitz constant")):
        x, d = max((bounds[i], d) for d, bounds in reports.items())
        print(f"# maximum {label} <= {upper(x)} at d={d}")


if __name__ == "__main__":
    main()

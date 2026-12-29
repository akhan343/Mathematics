#!/usr/bin/env python3
"""Independent exact replay of Paley product certificates. Python 3.10 or newer.

Run from the project root with python3 cross/check.py cross/records/*.json.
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
the entrywise bounds of FR09/CrossSystem.lean. The contraction has a fixed
point, hence a zero of F. Reflection and independent square scalings in
the two fields cover the omitted shifts.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import isqrt
from pathlib import Path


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


def reverse(order, label):
    return (-label) % 3 if order % 4 == 3 else label


def opposite(m, n, label):
    a, b = divmod(label, 3)
    return 3*reverse(m, a) + reverse(n, b)


def anchors(data):
    d2 = data["D"]**2
    A, B = data["A"], data["B"]
    M = 0
    for i in range(9):
        j = opposite(data["m"], data["n"], i)
        x, y = data["ar"][i], data["ai"][i]
        require(x*x + y*y == (0 if i == 0 else d2), f"bad a norm at {i}")
        require((x, -y) == (data["ar"][j], data["ai"][j]), f"bad a reflection at {i}")
        require(data["br"][i]**2 + data["bi"][i]**2 == d2, f"bad b norm at {i}")
        require(A[j] == [-c for c in A[i]], f"bad direction reflection at {i}")
        for row in (A[i], B[i]):
            require(max(map(abs, row)) <= 100*data["E"], f"oversized direction at {i}")
            M = max(M, sum(map(abs, row)))
    return Fraction(M, data["E"])


def prime_power(q):
    """The first nontrivial divisor is prime. Strip its full power."""
    require(q >= 3 and q % 2 == 1, f"{q} must be odd and at least 3")
    p = next((i for i in range(3, isqrt(q)+1, 2) if q % i == 0), q)
    r, degree = q, 0
    while r % p == 0:
        r //= p
        degree += 1
    require(r == 1, f"{q} is not a prime power")
    return p, degree


def remainder(poly, f, p):
    """Remainder modulo X**len(f) + sum f[i]*X**i, low coefficients first."""
    a = list(poly)
    e = len(f)
    for k in range(len(a)-1, e-1, -1):
        top = a[k] % p
        for i, c in enumerate(f):
            a[k-e+i] -= top*c
    return tuple(c % p for c in a[:e])


def irreducible(p, degree):
    """Trial division suffices since a reducible monic polynomial of degree
    e has a monic factor of degree at most floor(e/2).
    """
    if degree == 1:
        return (0,)  # quotient by X
    divisors = [g for i in range(1, degree//2+1) for g in product(range(p), repeat=i)]
    for f in product(range(p), repeat=degree):
        if f[0] and all(any(remainder(f+(1,), g, p)) for g in divisors):
            return f
    raise ValueError(f"no irreducible polynomial of degree {degree} over F_{p}")


def formula(q, t, i, j):
    """The count in CrossData.lean, checked against independent enumeration."""
    if t == 0:
        return (1 if i == 0 else q//2) if i == j else 0
    if i == 0:
        return int(j == reverse(q, t))
    if j == 0:
        return int(i == t)
    if i == reverse(q, t) and j == t:
        return q//4 + (1 if q % 4 == 3 else -1)
    return q//4


@cache
def paley_pairs(q):
    """Enumerate (rel(x-z),rel(-z)) for every z in F_q and three x.

    Choose representatives x of zero, the nonzero squares and nonsquares.
    Multiplication by a nonzero square permutes the field and preserves
    each label, so the counts only depend on the label of x.
    """
    p, e = prime_power(q)
    f = irreducible(p, e)

    def square(x):
        poly = [0]*(2*e-1)
        for i, a in enumerate(x):
            for j, b in enumerate(x):
                poly[i+j] += a*b
        return remainder(poly, f, p)

    def sub(x, y):
        return tuple((a-b) % p for a, b in zip(x, y, strict=True))

    field = list(product(range(p), repeat=e))
    zero = (0,)*e
    squares = {square(x) for x in field if x != zero}
    require(len(squares) == (q-1)//2 and zero not in squares, f"bad squares at q={q}")
    rel = {x: 0 if x == zero else 1 if x in squares else 2 for x in field}
    for x in field:
        require(rel[sub(zero, x)] == reverse(q, rel[x]), f"bad reversal at q={q}")
    reps = [next(x for x in field if rel[x] == t) for t in range(3)]
    pairs = [Counter((rel[sub(x, z)], rel[sub(zero, z)]) for z in field) for x in reps]
    for t, i, j in product(range(3), repeat=3):
        require(pairs[t][i, j] == formula(q, t, i, j),
                f"intersection mismatch at q={q}, labels {(t,i,j)}")
    return pairs


def weighted_pairs(P, Q, t):
    # The product vertices have independent choices of the two coordinates.
    u, v = divmod(t, 3)
    return Counter({(3*a+c, 3*b+d): w*z for (a,b),w in P[u].items()
                    for (c,d),z in Q[v].items()})


def readings(m, n):
    """Check that CrossSystem.lean reads exactly one representative per
    reversal orbit. A fixed shift is real by the transposition identity.
    """
    rows = []
    for t in range(1, 9):
        u = opposite(m, n, t)
        if t <= u:
            rows.append((t, False))
            if t < u:
                rows.append((t, True))
    if n % 4 == 3:
        expected = [(1 if i < 2 else i//2+2, i % 2 == 1) for i in range(8)]
    elif m % 4 == 3:
        expected = [(i+1 if i < 2 else i//2+2, i >= 2 and i % 2 == 1) for i in range(8)]
    else:
        expected = [(i+1, False) for i in range(8)]
    require(rows == expected, "incompatible reading order")
    return rows


def equations(data, P, Q):
    # F and J are integer numerators over D^2 and D^2 E respectively.
    m, n = data["m"], data["n"]
    F = [0]*8
    J = [[0]*8 for _ in range(8)]
    for r, (shift, imag) in enumerate(readings(m, n)):
        pairs = weighted_pairs(P, Q, shift)
        reverse_pairs = weighted_pairs(P, Q, opposite(m, n, shift))
        require(sum(pairs.values()) == m*n, f"missing vertices at shift {shift}")
        require(reverse_pairs == Counter({(y,x): w for (x,y),w in pairs.items()}),
                f"bad reflected intersection counts at {shift}")
        for (x,y), weight in pairs.items():
            for key in ("a", "b"):
                re, im, direction = data[key+"r"], data[key+"i"], data[key.upper()]
                # Weighted anchor times the conjugate of the second anchor.
                u = weight*(re[x]*re[y] + im[x]*im[y])
                v = weight*(im[x]*re[y] - re[x]*im[y])
                F[r] += v if imag else u
                # The derivative multiplies by 2i times the direction difference.
                for l in range(8):
                    scale = 2*(direction[x][l] - direction[y][l])
                    J[r][l] += scale*(u if imag else -v)
    return F, J


def check(path):
    data = parse(path)
    p, q = data["m"], data["n"]
    dimension = p*q
    require(p > 1 and q > 1 and dimension <= 1_000_000,
            "outside the dimension bound in CrossAnalysis.lean")
    require(p % 4 == 3 or q % 4 != 3, "the skew factor must come first in a mixed pair")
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

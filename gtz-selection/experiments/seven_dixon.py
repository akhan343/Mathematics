"""Integer degree checks for the trigonometric rank-three elimination.

Run python3 -IB experiments/seven_dixon.py. This verifies the direction
bases and the full table of degree bounds in seven_dixon.tex. The flag
--quick limits the checks to the first row and three varying parameters.
The flag --show prints the seven directions for every retained chart.
The largest symbolic determinants are theoretical and are not computed.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, gcd, lcm, prod
from pathlib import Path
from runpy import run_path

fiber = run_path(str(Path(__file__).with_name("fiber.py")))
charts = fiber["P"]
faces = charts["faces"]


def require(condition, *evidence):
    if not condition:
        raise ArithmeticError(evidence)


def mask(indices):
    return sum(1 << e for e in indices)


triangles = [mask(f) for f in faces]
pentads = [[mask(w) for _, w in a] for a in charts["cycles"]["PENTA"]]
hexads = [mask(w) for _, w in charts["cycles"]["HEXA"][0]]


@lru_cache(None)
def cost(m):
    """Check the cycle weights, including the f_0 f_j G_{0j}^2 terms."""
    h = max((m & u).bit_count() for u in hexads)
    p = [max((m & u).bit_count() for u in a) for a in pentads]
    t = [(m & u).bit_count() for u in triangles]
    s = 2 if all(i % 2 == 0 for i in t) else 1
    v = max(p[0] + p[i] + 2 * ((m >> (i - 1)) & 1) for i in range(1, 6))
    v = max(2 * h, 2 * max(p), 2 * max(t), v)
    return (v + 2 * s - 1) // (2 * s), s


def basis(chart):
    """Ternary vectors in the eight-equation kernel, plus affine axes."""
    key, support, A, free, omitted, _E, twist = chart
    require(not twist and len(omitted) <= 2)
    # Each omitted triple has at least two neighbors even on just this support.
    for t in range(20):
        if t not in support:
            n = sum(bool(triangles[t] & triangles[j]) for j in support)
            require(n >= 2, key, t, n)
    pool = {(1, e, 1, tuple(int(i == e) for i in range(15))) for e in omitted}
    # The unreduced exponents are twice the identity on the free pairs.
    _, _, B, _ = charts["solve"](support, A)
    for j, e in enumerate(free):
        require(B[e] == tuple(2 * int(j == i) for i in range(len(free))))
    for vals in product((-1, 0, 1), repeat=len(free)):
        if next((x for x in vals if x), 0) != 1:
            continue
        a = [0] * 15
        for e, r in B.items():
            v = sum(x * y for x, y in zip(r, vals))
            require(v % 2 == 0)
            if abs(v) > 2:
                break
            a[e] = v // 2
        else:
            c, s = cost(mask(j for j, v in enumerate(a) if v))
            pool.add((c, 15, s, tuple(a)))
    ans = []
    reduced = {}
    for c, e, s, a in sorted(pool):
        v = list(a)
        for i, w in reduced.items():
            if v[i]:
                v = [x * w[i] - y * v[i] for x, y in zip(v, w)]
        if any(v):
            reduced[next(i for i, x in enumerate(v) if x)] = v
            ans.append((c, e, s, a))
            require(
                all(sum(x * a[j] for j, x in row.items()) == 0 for row in A.values())
            )
        if len(ans) == 7:
            break
    require(len(ans) == 7, key)
    require(tuple(u[1] for u in ans[: len(omitted)]) == omitted)
    return tuple(ans)


def contact_rows(support, axes):
    """Angular coefficients for all possible additionally active triangles."""
    rows = set()
    for t, (i, j, l) in enumerate(faces):
        if t in support:
            continue
        for p, q in product((-1, 1), repeat=2):
            row = []
            for _, _, s, a in axes:
                v = a[i] + p * a[j] + q * a[l]
                require(v % s == 0)
                row.append(v // s)
            if not any(row):
                continue
            if next(x for x in row if x) < 0:
                row = [-x for x in row]
            require(max(row) <= 2 and min(row) >= -2)
            rows.add(tuple(row))
    return sorted(rows)


def primitive(v):
    d = gcd(*v)
    if d == 0:
        return ()
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x // d for x in v)


def insert(B, I, r):
    """Primitive reduced echelon rows B with pivots I, in insertion order."""
    for p, a in zip(I, B):
        if r[p]:
            r = primitive(tuple(a[p] * x - r[p] * y for x, y in zip(r, a)))
            if not r:
                return None
    r = primitive(r)
    p = next(i for i, u in enumerate(r) if u)
    B = tuple(
        primitive(tuple(r[p] * x - a[p] * y for x, y in zip(a, r))) if a[p] else a
        for a in B
    )
    return B + (r,), I + (p,)


def weight(B, I, w):
    """Product of the weighted lengths of primitive free directions."""
    out = 1
    for j, t in enumerate(w):
        if j in I:
            continue
        q = lcm(*(r[p] // gcd(r[p], r[j]) for p, r in zip(I, B)))
        out *= t * q + sum(w[p] * (abs(r[j]) * q // r[p]) for p, r in zip(I, B))
    return out


# Columns indexed by h = 0,1,2,3. For h=0 this includes 1/2
# for each affine axis, using its sharper degree bound.
table = {
    3: (1, 6, 5, 1),
    4: (2, 12, 20, 11),
    5: (4, 36, 100, 65),
    6: (8, 96, 400, 594),
    7: (18, 432, 2058, 4563),
}


def bounds(k, data):
    maxima = [0] * 4
    counts = Counter()
    for key, (support, axes) in data.items():
        w = tuple(t[0] for t in axes[:k])
        b = sum(e < 15 for _, e, _, _ in axes[:k])
        rows = contact_rows(support, axes[:k])
        maxima[0] = max(maxima[0], prod(w) // (2**b))
        require(prod(w) <= table[k][0] * 2**b, key, k)
        counts[0] += 1

        def visit(B, I, j, w=w, rows=rows):
            # A superset of the possibilities, since multiple rows for
            # a single contact may be chosen here.
            h = len(I)
            if h:
                maxima[h] = max(maxima[h], weight(B, I, w))
                counts[h] += 1
            if h < 3:
                for i in range(j, len(rows)):
                    child = insert(B, I, rows[i])
                    if child is not None:
                        visit(*child, i + 1)

        visit((), (), 0)
    require(tuple(maxima) == table[k], k, maxima)
    d = [factorial(k - h) * 6 ** (k - h) * v for h, v in enumerate(maxima)]
    print(
        "k",
        k,
        "independent row sets",
        [counts[h] for h in range(4)],
        "products",
        maxima,
        "degrees",
        d,
        flush=True,
    )


def mass_degree():
    # At k=7 all input phases are free and all angle equations homogeneous.
    # Coefficients for a chosen translate lie in the real subfield of
    # Q(i,zeta_Delta). For Delta=1 or 2 this is Q. For even Delta > 2,
    # zeta_Delta satisfies x^(Delta/2)+1=0.
    relative = []
    absolute = []
    for h, p in enumerate(table[7]):
        k = 7 - h
        limit = factorial(h) * 2**h
        phase_degree = max(d if d % 2 else d // 2 for d in range(1, limit + 1))
        n = factorial(k + 1) * 4**k * p
        relative.append(n)
        absolute.append(2 * n * phase_degree)
    require(max(absolute) == 23781703680, absolute)
    print("Relative squared-objective degrees", relative)
    print("Absolute C_3 degrees", absolute)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    retained = fiber["retained"]()
    data = {x[0]: (x[1], basis(x)) for x in charts["charts"]() if x[0] in retained}
    require(len(data) == 123)
    if args.show:
        for key, (_, axes) in data.items():
            print("Chart", key)
            for axis in axes:
                print(axis)
    for k in range(3, 4 if args.quick else 8):
        bounds(k, data)
    if not args.quick:
        mass_degree()

"""Five continuous inputs for the seven-parameter rank-three test.

The default command checks the two directions and univariate degree bounds
on every retained chart. Use --sample for the bivariate eliminations at a
specific rational base, or --chart I J 0 --base A B C D E for one chart.
The --show option emits the candidate polynomials, low coefficient first.
These are necessary candidates at a global minimum. No sample certifies
absence of a counterexample on the full domain.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

base_path = Path(__file__).resolve().parent
fiber = run_path(str(base_path / "fiber.py"))
audit = run_path(str(base_path / "seven_audit.py"))
seven = fiber["P"]
pairs, triples, edges = seven["pairs"], seven["ts"], seven["faces"]
labels = range(6)


def check(condition, *evidence):
    if not condition:
        raise ArithmeticError(evidence)


def rotations(chart):
    """One representative per usable center. All five spoke signs are nonzero."""
    _, s, A, _, omitted, E, _ = chart
    for i in labels:
        spoke = [e for e, p in enumerate(pairs) if i in p]
        if set(spoke) & set(omitted):
            continue
        d = sum(i in triples[t] for t in s)
        if d < 3:
            continue
        for signs in product((-1, 1), repeat=4):
            r = dict(zip(spoke, (1,) + signs))
            if all(sum(r.get(e, 0) * u for e, u in a.items()) == 0 for a in A.values()):
                check(set(spoke) <= set(E))
                yield i, d, r
                break


def directions(chart):
    """Use each affine input first, followed by the first suitable centers."""
    key, _s, _, free, omitted, E, t = chart
    check(not t and len(omitted) <= 2)
    axes = [(None, e, {}) for e in omitted]
    for _ in range(2 - len(axes)):
        seen = {u for u, _, _ in axes}
        axes.append(
            next(
                z for z in rotations(chart) if z[0] not in seen and (axes or z[1] >= 4)
            )
        )
    check(len(axes) == 2, key)
    # Lift the directions from edges back to the independent phase coordinates.
    rows = [E[e] for e in free]
    det = audit["integer_det"](rows)
    check(abs(det) == 1)
    coords = []
    for i, _, r in axes:
        if i is None:
            continue
        v = []
        for j in range(len(free)):
            M = [row[:j] + (r.get(e, 0),) + row[j + 1 :] for e, row in zip(free, rows)]
            v.append(audit["integer_det"](M) * det)
        for e, row in E.items():
            check(sum(a * b for a, b in zip(v, row)) == r.get(e, 0))
        coords.append(v)
    keep = next(
        J
        for J in combinations(range(len(free)), len(coords))
        if audit["integer_det"]([[v[j] for j in J] for v in coords])
    )
    check(len(free) - len(keep) == 5)
    return axes, keep


def support_shape(chart):
    axes, _ = directions(chart)
    key, s, _, _, omitted, _, _ = chart
    variable = Counter()
    for t, labels_ in enumerate(triples):
        if t in s:
            continue
        booleans = tuple(
            i in labels_ if i is not None else e in edges[t] for i, e, _ in axes
        )
        variable[booleans] += 1
    a, b, m = variable[True, False], variable[False, True], variable[True, True]
    if not omitted:
        check(a + m <= 6 and b + m <= 7 and 1 <= m <= 3, key)
    elif len(omitted) == 1:
        check(a + m == 4 and b + m <= 7 and m == 1, key)
    else:
        check(a + m == 4 and b + m == 4 and m <= 1, key)
    return len(omitted), m


# Bivariate polynomials in X,Y as sparse coefficient dictionaries.
one = {(0, 0): 1}
X = {(1, 0): 1}
Y = {(0, 1): 1}


def plus(*a):
    c = {}
    for p in a:
        for k, u in p.items():
            c[k] = c.get(k, 0) + u
    return {k: u for k, u in c.items() if u}


def times(*a):
    c = one
    for p in a:
        if not isinstance(p, dict):
            p = {(0, 0): p} if p else {}
        z = {}
        for (i, j), v in p.items():
            for (l, r), u in c.items():
                z[i + l, j + r] = z.get((i + l, j + r), 0) + u * v
        c = {k: u for k, u in z.items() if u}
    return c


def derivative(p, axis):
    return {
        (i - int(axis == 0), j - int(axis == 1)): u * (i, j)[axis]
        for (i, j), u in p.items()
        if (i, j)[axis]
    }


def degrees(p):
    return tuple(max((e[k] for e in p), default=-1) for k in range(2))


def bounded(p, i, j):
    a, b = degrees(p)
    check(a <= i and b <= j, (a, b), (i, j))


def normalize(p):
    if not p:
        return {}
    q = lcm(*(x.denominator for x in p.values()))
    a = {k: x.numerator * (q // x.denominator) for k, x in p.items()}
    h = gcd(*a.values())
    if a[max(a)] < 0:
        h = -h
    return {k: v // h for k, v in a.items()}


def quotient(p, q):
    """Exact division by a primitive divisor or a denominator with leading one."""
    check(q)
    p = p.copy()
    out = {}
    i, j = max(q)
    c = q[i, j]
    while p:
        u, v = max(p)
        check(i <= u and j <= v, (u, v), (i, j))
        if c == 1:
            w = p[u, v]
        else:
            w, r = divmod(p[u, v], c)
            check(not r)
        out[u - i, v - j] = w
        for (a, b), t in q.items():
            k = a + u - i, b + v - j
            p[k] = p.get(k, 0) - w * t
            if not p[k]:
                del p[k]
    return out


def slot(p, axis, d):
    return {
        (i if axis else 0, j if not axis else 0): v
        for (i, j), v in p.items()
        if (i, j)[axis] == d
    }


def relatively_prime_mod(u, v):
    # A unit gcd modulo a prime certifies coprimality over Q when both
    # leading coefficients survive. The fallback uses exact integer gcds.
    m = 65537
    u = [x % m for x in u]
    v = [x % m for x in v]
    if not u[-1] or not v[-1]:
        return False
    while v:
        t = pow(v[-1], -1, m)
        while len(u) >= len(v):
            a = t * u[-1]
            for i, x in enumerate(v, -len(v)):
                u[i] = (u[i] - a * x) % m
            while u and not u[-1]:
                u.pop()
        u, v = v, u
    return len(u) == 1


def univariate_gcd(p, q):
    if (
        p
        and q
        and relatively_prime_mod(
            [p.get((0, j), 0) for j in range(degrees(p)[1] + 1)],
            [q.get((0, j), 0) for j in range(degrees(q)[1] + 1)],
        )
    ):
        return one
    # Univariate in y, primitive integer pseudo-remainders.
    while q:
        j = degrees(q)[1]
        while p and degrees(p)[1] >= j:
            k = degrees(p)[1]
            p = normalize(plus(times(q[0, j], p), times(-p[0, k], {(0, k - j): 1}, q)))
        p, q = q, p
    return normalize(p)


def content(p):
    # Factors depending only on y.
    h = {}
    for j in range(degrees(p)[0] + 1):
        h = univariate_gcd(h, normalize(slot(p, 0, j)))
        if h == one:
            break
    return h


def swap(p):
    return {(j, i): v for (i, j), v in p.items()}


def common(p, q):
    """Bivariate gcd using primitive pseudo-remainders over Z[Y]."""
    p, q = normalize(p), normalize(q)
    if not p or not q:
        return p or q
    a, b = content(p), content(q)
    p, q = quotient(p, a), quotient(q, b)
    h = univariate_gcd(a, b)
    if any(
        relatively_prime_mod(
            coefficients(p, y, degrees(p)[0]), coefficients(q, y, degrees(q)[0])
        )
        for y in (2, 3, 7)
    ):
        return h
    while q:
        j = degrees(q)[0]
        if j == 0:
            return h
        c = slot(q, 0, j)
        while p and degrees(p)[0] >= j:
            k = degrees(p)[0]
            p = normalize(
                plus(times(c, p), times(-1, slot(p, 0, k), {(k - j, 0): 1}, q))
            )
        if p:
            p = quotient(p, content(p))
        p, q = q, p
    return normalize(times(h, p))


def simple(p):
    if not p:
        return {}
    return quotient(p, common(p, common(derivative(p, 0), derivative(p, 1))))


def separate(p):
    """Extract vertical, horizontal, and mixed parts after square-free reduction."""
    if not p:
        return one, one, one
    p = simple(normalize(p))
    v, h = swap(content(swap(p))), content(p)
    return v, h, quotient(p, times(v, h))


def determinant(M):
    a = [row[:] for row in M]
    previous = 1
    sign = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        d = a[i][i]
        for j in range(i + 1, len(a)):
            for h in range(i + 1, len(a)):
                z, r = divmod(d * a[j][h] - a[i][h] * a[j][i], previous)
                check(not r)
                a[j][h] = z
        previous = d
    return sign * previous


def coefficients(p, y, k):
    c = [0] * (k + 1)
    for (i, j), u in p.items():
        c[i] += u * y**j
    return c


def resultant(p, q):
    """Sylvester determinant in X at integer values of Y, then exact interpolation."""
    check(p and q)
    a, b = degrees(p)
    c, d = degrees(q)
    n = a * d + b * c

    def value(y):
        u = coefficients(p, y, a)
        v = coefficients(q, y, c)
        return determinant(
            [[0] * j + u + [0] * (c - 1 - j) for j in range(c)]
            + [[0] * j + v + [0] * (a - 1 - j) for j in range(a)]
        )

    w = [value(k) for k in range(n + 1)]
    out = {}
    falling = one
    scale = 1
    for j in range(n + 1):
        u, r = divmod(w[0], scale)
        check(not r)
        out = plus(out, times(u, falling))
        falling = times(falling, plus(Y, times(-j)))
        scale *= j + 1
        w = [y - x for x, y in pairwise(w)]
    check(out and coefficients(out, n + 1, 0)[0] == value(n + 1))
    return normalize(out)


def bivariate(chart, base):
    axes, drop = directions(chart)
    _, s, _, free, _omitted, E, _ = chart
    # The independent Cayley phases not reserved for the two axes.
    B = iter(base)
    Z = [(1, 0) if j in drop else seven["phase"](next(B)) for j in range(len(free))]
    stars = {
        i: plus(one, times(t, t)) for t, (i, _, _) in zip((X, Y), axes) if i is not None
    }
    angles = [1 + int(i is not None) for i, _, _ in axes]

    def denom(v):
        return times(*(stars[i] for i in stars if i in v))

    den = [denom(p) for p in pairs]
    edge = {}
    for t, (i, j, _) in zip((X, Y), axes):
        if i is None:
            edge[j] = t
    for e, v in E.items():
        a, b = 1, 0
        for k, (x, y) in zip(v, Z):
            if k:
                a, b = seven["times"]((a, b), (x, k * y))
        u, w = times(a), times(b)
        for t, (_, _, r) in zip((X, Y), axes):
            if e in r:
                u, w = plus(u, times(-r[e], t, w)), plus(w, times(r[e], t, u))
        edge[e] = u
    tests = []
    for j, (i, k, l) in enumerate(edges):
        D = denom(triples[j])
        d = plus(
            D,
            times(2, edge[i], edge[k], edge[l]),
            *(times(-1, edge[e], edge[e], quotient(D, den[e])) for e in (i, k, l)),
        )
        if j in s:
            check(not d, j)
        else:
            bounded(d, 2, 2)
            tests.append(normalize(d))

    def cycles(words):
        return plus(*(times(c, *(edge[j] for j in chain)) for c, chain in words))

    f = [
        times(stars.get(i, one), cycles(words))
        for i, words in enumerate(seven["cycles"]["PENTA"])
    ]
    h = cycles(seven["cycles"]["HEXA"][0])
    S = normalize(plus(*f))
    L = normalize(
        plus(
            times(h, h),
            *(
                times(4, edge[j], edge[j], quotient(times(f[0], f[j + 1]), den[j]))
                for j in range(5)
            ),
        )
    )
    a, b = angles
    bounded(S, a, b)
    bounded(L, 2 * a, 2 * b)
    return a, b, S, L, tests


def candidates(a, b, S, L, tests):
    """Return the polynomials generating the finite Y list and an upper bound on its size."""
    if not S or not L:
        return {}, 0
    W = [
        plus(times(2, L, derivative(S, i)), times(-1, S, derivative(L, i)))
        for i in (0, 1)
    ]
    u, w = W
    bounded(u, 3 * a - 2, 3 * b)
    bounded(w, 3 * a, 3 * b - 2)
    ans = {}

    def put(name, p):
        if not p:
            return
        bounded(p, 0, 52)
        if degrees(p)[1] > 0:
            ans[name] = normalize(p)

    if a == 2:
        for j, d in enumerate(tests):
            put("pole_det_" + str(j), slot(d, 0, 2))
        put("pole_derivative", slot(w, 0, 3 * a))
    # Avoid forming a high-degree squarefree product of the univariate factors.
    V, H, P = one, one, one
    for d in tests:
        v, h, p = separate(d)
        V, H, P = times(V, v), times(H, h), times(P, p)
    V, H, P = simple(V), simple(H), simple(P)
    bounded(V, 11, 0)
    bounded(H, 0, 13)
    bounded(P, 3, 3)
    put("horizontal", H)
    if degrees(V)[0] > 0:
        if degrees(P)[0] > 0:
            put("vertical_meets_mixed", resultant(V, P))
        vv = quotient(V, common(V, w))
        if degrees(vv)[0] > 0:
            put("vertical_derivative", resultant(vv, w))
    if degrees(P)[0] > 0:
        dx, dy = derivative(P, 0), derivative(P, 1)
        put("mixed_projection", resultant(P, dx))
        tangent = plus(times(dx, w), times(-1, dy, u))
        pp = quotient(P, common(P, tangent))
        if degrees(pp)[0] > 0:
            put("mixed_derivative", resultant(pp, tangent))
    if u or w:
        C = common(u, w)
        if u and w:
            put("stationary", resultant(quotient(u, C), quotient(w, C)))
        # For a common critical component only the projection critical
        # values matter. Vertical lines alone create no such values.
        v, h, p = separate(C)
        put("stationary_horizontal", h)
        p = times(v, p)
        if degrees(p)[0] > 0:
            put("stationary_projection", resultant(p, derivative(p, 0)))
    n = int(b == 2) + sum(degrees(p)[1] for p in ans.values())
    check(n <= 224, n)
    return ans, n


def verify_degeneracies():
    f = plus(one, X, Y)
    g = plus(X, times(Y, Y))
    h = plus(X, times(-1))
    s = plus(Y, times(-3))
    v, w, p = separate(times(f, f, g, g, h, h, s, s, s))
    check((v, w, p) == (h, s, times(f, g)))
    check(common(times(f, g), times(g, h)) == g)
    check(resultant(f, g) == plus(times(Y, Y), times(-1, Y), times(-1)))
    for L in (one, s, times(f, f), times(h, h)):
        for U in (one, h, s, f, g):
            candidates(2, 2, U, L, [{}, times(h, s), times(f, f), g])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--chart", type=int, nargs=3)
    parser.add_argument(
        "--base",
        nargs=5,
        type=lambda z: None if z == "inf" else Q(z),
        default=(Q(1, 4), Q(-2, 5), Q(3, 7), Q(4, 3), Q(-5, 9)),
    )
    args = parser.parse_args()
    verify_degeneracies()
    keys = fiber["retained"]()
    if args.chart and tuple(args.chart) not in keys:
        parser.error("Choose a retained chart")
    counts = Counter()
    projected = Counter()
    for chart in seven["charts"]():
        key = chart[0]
        if key not in keys or (args.chart and tuple(args.chart) != key):
            continue
        counts[support_shape(chart)] += 1
        if not (args.chart or args.sample or args.show):
            continue
        a, b, S, L, D = bivariate(chart, args.base)
        polys, n = candidates(a, b, S, L, D)
        projected[n] += 1
        if args.chart or args.show:
            print("Key", key, "axes and reserved phase coordinates", directions(chart))
            print("Y pole", b == 2, "candidate count bound", n)
            print(
                "Polynomial degrees", {tag: degrees(p)[1] for tag, p in polys.items()}
            )
            if args.show:
                for tag, p in polys.items():
                    print(tag, [p.get((0, j), 0) for j in range(degrees(p)[1] + 1)])
    print(
        "Charts by affine count and number of mixed residual triples",
        sorted(counts.items()),
    )
    check(sum(counts.values()) == (1 if args.chart else 123))
    if projected:
        print(
            "Sample count",
            sum(projected.values()),
            "largest candidate count bound",
            max(projected),
        )

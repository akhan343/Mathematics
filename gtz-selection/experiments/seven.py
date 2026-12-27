"""Generate seven-real-variable tests for rank three in rational functions.

All sets and edge indices are zero based in lexicographic order. No numerical
routines or external files are required. See seven.tex for the proof.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import runpy
import argparse

cycles = runpy.run_path(str(Path(__file__).with_name("plucker2pentad.py")))
labels = tuple(range(6))
pairs = tuple(combinations(labels, 2))
ts = tuple(combinations(labels, 3))
pos = {t: j for j, t in enumerate(ts)}
faces = tuple(tuple(pairs.index(e) for e in combinations(t, 2)) for t in ts)
assert pairs == cycles["EDGES"]
extra = (0, 1, 2, 4, 6, 9, 11, 16)
closed = (0, 1, 4, 11, 13, 17, 18, 19)
images = tuple(
    tuple(pos[tuple(sorted(p[i] for i in t))] for t in ts) for p in permutations(labels)
)


def orbit(F):
    return {tuple(sorted(g[t] for t in F)) for g in images}


def allowed(F):
    T = [set(ts[t]) for t in F]
    d = sorted(sum(i in t for t in T) for i in labels)
    if d[0] < 3 or d[5] > len(T) - 3 or sum(d[:3]) < 10:
        return False
    for e in map(set, pairs):
        if sum(e <= t for t in T) > 3 or sum(e.isdisjoint(t) for t in T) > 3:
            return False
        if all(len(t & e) == 1 for t in T):
            if any(all(t ^ e in T for t in T if i in t) for i in e):
                return False
    return True


def families(m):
    used = set()
    for F in combinations(range(20), m):
        if F in used:
            continue
        used.update(orbit(F))
        if allowed(F):
            yield F


def peel(F):
    """Return an order on rows and private columns and the unpeeled indices."""
    R = list(F)
    steps = []
    while R:
        count = Counter(e for r in R for e in faces[r])
        singles = [(t, e) for t in R for e in faces[t] if count[e] == 1]
        if not singles:
            break
        t, e = min(singles)
        steps.append((t, e))
        R.remove(t)
    return steps, tuple(R)


@lru_cache(None)
def supports():
    S = tuple(families(8))
    assert len(S) == 63 and [F for F in S if peel(F)[1]] == [closed]
    assert not peel(extra)[1]
    return S + (extra,)


def coverage():
    base = set().union(*(orbit(F) for F in supports()[:-1] if F != closed))
    assert len(orbit(extra) & set().union(*(orbit(F) for F in supports()[:-1]))) == 0
    print(
        "Eight-family orbits",
        len(supports()) - 1,
        "closed",
        closed,
        "additional support",
        extra,
    )
    for m in range(9, 12):
        S = list(families(m))
        missing = [F for F in S if not any(s in base for s in combinations(F, 8))]
        assert all(any(s in orbit(extra) for s in combinations(F, 8)) for F in missing)
        print(m, "orbits", len(S), "using extra", len(missing))


def signings(F):
    """Fix incidences on a maximal forest to +1 by row and column flips."""
    parent = list(range(35))

    def root(x):
        while x != parent[x]:
            x = parent[x]
        return x

    free = []
    for t in F:
        for j in faces[t]:
            a, b = root(t), root(j + 20)
            if a == b:
                free.append((t, j))
            else:
                parent[a] = b
    for bits in product([1, -1], repeat=len(free)):
        flips = dict(zip(free, bits))
        yield {t: {j: flips.get((t, j), 1) for j in faces[t]} for t in F}


def solve(F, A):
    """Integer elimination. For the one closed surface first remove a cycle.
    Each free circle variable is the square of a Cayley phase. Return None
    precisely for a dependent closed pattern.
    """
    exponents = {}
    steps, core = peel(F)
    used = {e for t in F for e in faces[t]}
    omitted = tuple(sorted(set(range(15)) - used))
    if not core:
        pivots = {e for t, e in steps}
        free = tuple(sorted(used - pivots))
        for j, e in enumerate(free):
            exponents[e] = tuple(2 * int(j == k) for k in range(len(free)))
        for t, e in reversed(steps):
            exponents[e] = tuple(
                -sum(A[t][f] * exponents[f][k] for f in A[t] if f != e) * A[t][e]
                for k in range(len(free))
            )
        return free, omitted, exponents, [()]
    assert F == closed and core == F
    # The columns each have two signed entries. Find spanning tree columns.
    endpoints = {e: tuple(t for t in F if e in A[t]) for e in sorted(used)}
    assert all(len(p) == 2 for p in endpoints.values())
    tree = []
    reached = {F[0]}
    while len(reached) < len(F):
        e = next(e for e, p in endpoints.items() if len(set(p) & reached) == 1)
        t = next(x for x in endpoints[e] if x not in reached)
        tree.append((t, e))
        reached.add(t)
    chords = tuple(sorted(used - {e for t, e in tree}))
    # Express tree variables as signed combinations of chord angles.
    B = {
        e: tuple(int(j == k) for k in range(len(chords))) for j, e in enumerate(chords)
    }
    for t, e in reversed(tree):
        B[e] = tuple(
            -sum(A[t][f] * B[f][k] for f in A[t] if f != e) * A[t][e]
            for k in range(len(chords))
        )
    root = F[0]
    c = tuple(sum(A[root][f] * B[f][k] for f in A[root]) for k in range(len(chords)))
    assert all(abs(x) in (0, 2) for x in c)
    if not any(c):
        return None
    p = next(k for k in range(len(c)) if c[k])
    free = tuple(e for k, e in enumerate(chords) if k != p)
    twist = tuple(e for e in sorted(used) if B[e][p] % 2)
    for e, b in B.items():
        exponents[e] = tuple(
            2 * b[k] - b[p] * c[k] * (c[p] // 2) for k in range(len(chords)) if k != p
        )
    return free, omitted, exponents, [(), twist]


def reduce_basis(E):
    """Column additions are invertible over the integer lattice. Dividing all
    exponents by two preserves the image because circle squaring is onto."""
    B = list(zip(*E.values()))
    n = len(B)

    def score(z):
        return max(map(abs, z)), sum(a * a for a in z)

    while True:
        for i, j, d in product(range(n), range(n), [-1, 1]):
            if i == j:
                continue
            a = tuple(x + d * y for x, y in zip(B[i], B[j]))
            if score(a) < score(B[i]):
                B[i] = a
                break
        else:
            break
    assert all(u in (-2, 0, 2) for z in B for u in z)
    return {e: tuple(x // 2 for x in a) for e, a in zip(E, zip(*B), strict=True)}


def charts():
    for i, F in enumerate(supports()):
        for j, A in enumerate(signings(F)):
            result = solve(F, A)
            if result is None:
                continue
            free, omitted, E, twists = result
            for l, e in enumerate(free):
                assert E[e] == tuple(2 * int(h == l) for h in range(len(free)))
                assert all(e not in twist for twist in twists)
            E = reduce_basis(E)
            for k, twist in enumerate(twists):
                yield (i, j, k), F, A, free, omitted, E, twist


def times(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u)


def phase(t):
    if t is None:
        return (-1, 0)
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def evaluate(chart, params):
    _, F, A, free, omitted, E, twist = chart
    if len(params) != 7:
        raise ValueError("expected seven numbers")
    # Exact over fractions. Also accepts real approximations for discovery.
    v = [None] * 15
    for e, t in zip(omitted, params[len(free) :]):
        if t is None:
            raise ValueError("Infinity is reserved for a phase")
        v[e] = t
    Z = [phase(t) for t in params[: len(free)]]
    for e, b in E.items():
        z = (-1 if e in twist else 1, 0)
        for a, (x, y) in zip(b, Z):
            for _ in range(abs(a)):
                z = times(z, (x, y if a > 0 else -y))
        v[e] = z[0]
    return tuple(v)


def dets(v):
    for tri in faces:
        a, b, c = (v[i] for i in tri)
        yield 1 + 2 * a * b * c - a * a - b * b - c * c


def test(v):
    """Strict inequalities after the weak determinant tests, no square roots."""
    if any(d > 0 for d in dets(v)):
        return False
    f, h = cycles["polynomials"](v)
    # h here is twice the manuscript h. Double f as well.
    sign = 1 if f[0] > 0 else -1
    x = [2 * sign * z for z in f]
    u = [sign * z for z in h]
    if min(x) <= 0:
        return False
    L = u[0] ** 2 + x[0] * sum(x[j] * v[j - 1] ** 2 for j in range(1, 6))
    return (
        L > 0
        and sum(x) ** 2 > 16 * L
        and all(y < 0 or y * y < L for y in map(sum, zip(x, u)))
    )


def check():
    coverage()
    n = Counter()
    mx = 0
    point = tuple(Q(i, 9) for i in range(-3, 4))
    examples = set()
    for chart in charts():
        key, F, A, free, omitted, E, twist = chart
        assert sorted([*omitted, *E]) == list(range(15))
        assert len(free) + len(omitted) == 7
        for t in F:
            assert not sum(e in twist for e in A[t]) % 2
            assert all(
                sum(A[t][e] * E[e][j] for e in A[t]) == 0 for j in range(len(free))
            )
        assert all(abs(x) <= 1 for row in E.values() for x in row)
        d_inf = list(dets(evaluate(chart, (None,) * len(free) + point[len(free) :])))
        assert all(d_inf[t] == 0 for t in F)
        mx = max(mx, max(sum(map(abs, b)) for b in E.values()))
        v = evaluate(chart, point)
        d = list(dets(v))
        assert all(d[t] == 0 for t in F)
        n[(F == closed, key[2], len(omitted))] += 1
        if test(v):
            examples.add(key)
    print(
        "Chart counts by closed support, twist bit and unconstrained edges",
        sorted(n.items()),
    )
    print("Total charts", sum(n.values()), "maximum exponent row sum", mx)
    print(
        "Checks per chart: all signed exponent identities and eight exact determinant zeros."
    )
    print("One rational point per chart tested. Obstructions:", sorted(examples))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--chart", nargs=3, type=int, metavar=("SUPPORT", "SIGN", "BRANCH"))
    p.add_argument("--point", nargs=7, type=lambda z: None if z == "inf" else Q(z))
    args = p.parse_args()
    if args.chart is None:
        check()
    else:
        C = next((c for c in charts() if c[0] == tuple(args.chart)), None)
        if C is None:
            p.error("no such chart")
        print(
            "Key, support, rows, free phases, unused edges, exponent vectors, sign twist",
            C,
        )
        if args.point:
            v = evaluate(C, args.point)
            print("G entries", v)
            print("Determinants", list(dets(v)))
            print("Obstruction", test(v))

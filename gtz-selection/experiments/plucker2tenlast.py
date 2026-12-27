"""Exact checks for the three final ten-contact rank-one patterns."""

import sys
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2cells import eliminate
from plucker2eleven_check import (
    HEXA,
    PENTA,
    add,
    cell_parts,
    check_test,
    collect,
    components,
    forms,
    interp,
    mul,
    pairs,
    reordered,
    transform,
)
from plucker2ten import check, construct, matrix_sets, similar, vertex_key, vertices


def families():
    yield 2, 0, ((0, 0), (2, 2))
    yield 2, 0, ((0, 2), (2, 2))
    yield 2, 1, ((0, 0), (1, 1), (2, 2))


def catalog(stats=None):
    if stats is None:
        stats = Counter()
    seen = {}
    for b, d, holes in families():
        stats["patterns"] += 1
        for R, m in matrix_sets(b, d, holes):
            for A, vs in construct(R, m, b, d, holes):
                stats["cells"] += 1
                image = vertices(A, vs)
                scale = lcm(*(x.denominator for v in image for x in v))
                grid = tuple(tuple(int(x * scale) for x in v) for v in image)
                key = scale, vertex_key(grid)
                bucket = seen.setdefault(key, [])
                if any(similar(grid, item) for item in bucket):
                    continue
                bucket.append(grid)
                stats[b, d] += 1
                yield b, d, holes, A, vs, image


def sign_test(f, n, v, order, disjoint=False):
    check(sorted(order) == list(range(len(v))), "incorrect order")
    m, d = transform(f, n, v)
    if not d:
        return 0
    N, g = reordered(m, d, order)
    if not disjoint:
        count = interp(g, N)
        check(count >= 0, "coefficient check failed")
        return count
    check(len(order) == 4, "disjoint shape")
    total = 0
    for z in eliminate(N, g):
        t = {}
        for (x, y, r), c in z.items():
            q, e = divmod(r + x, N)
            t[y - x, -x, e] = -c if q % 2 else c
        k = interp(t, N)
        check(k >= 0, "disjoint sign check")
        total += k
    return total


def direction(A, d, holes, velocity):
    """Check that minus the velocity respects every active angular half-space."""
    check(len(velocity) == 15 and all(type(a) is int for a in velocity), "velocity")
    for e, (i, j) in enumerate(pairs):
        if j < 3:
            check(velocity[e] == 0 and A[e][-1] == -1 and not any(A[e][:-1]), "fixed S")
    for T in combinations(range(6), 3):
        labels = [q for q in T if q < 3]
        if len(labels) > 1 or (not labels and not d):
            continue
        if labels and (labels[0], 9 - sum(T) + labels[0]) in holes:
            continue
        i, j, k = T
        ids = list(map(pairs.index, ((i, j), (i, k), (j, k))))
        for a, b in product((-1, 1), repeat=2):
            r = list(zip((a, b, a * b), ids))
            if sum(s * velocity[e] for s, e in r) > 0:
                continue
            if all(
                sum(s * A[e][m] for s, e in r) == int(m == len(A[0]) - 1)
                for m in range(len(A[0]))
            ):
                break
        else:
            raise ArithmeticError(("angular direction", T))


def derivative(A, v, x, n):
    """Directional derivatives. The displacement of G01 is x, independently."""
    check(type(x) is int and n % 2 == 0, "edge speed and phase")
    V = [list(r[:-1]) + [Q(y), r[-1]] for r, y in zip(A, v)]
    m, _G, form = components(V)
    check(m == n and pairs[0] == (0, 1), "cycle convention")

    def jet(words, scale):
        value = Counter()
        change = Counter()
        for e, c in form(words).items():
            value[e[:-2] + (e[-1],)] += scale * c
            q, r = divmod(e[-1] + n // 2, n)
            change[e[:-2] + (r,)] += (-1 if q else 1) * scale * c * e[-2]
        if x:
            for e, c in form([(a, b) for a, b in words if 0 in b]).items():
                change[e[:-2] + (e[-1],)] += x * scale * c
        return collect(value, n), collect(change, n)

    def times(U, V):
        a, b = U
        c, d = V
        return collect(mul(a, c, n), n), collect(
            add((1, mul(b, c, n)), (1, mul(a, d, n))), n
        )

    def total(*terms):
        return tuple(collect(add(*[(c, v[i]) for c, v in terms]), n) for i in (0, 1))

    X = [jet(w, 16) for w in PENTA]
    h = jet(HEXA[0], 4)
    S = total(*[(1, z) for z in X])
    S2 = times(S, S)
    R = total(
        *[
            (1, times(z, times(g, g)))
            for z, g in zip(X[1:], [jet([(1, (j,))], 1) for j in range(5)])
        ]
    )
    gap = total((16, times(h, h)), (4, times(X[0], R)), (-1, S2))
    return gap, S2


def verify(case, test, stats):
    if test[0] != "tree":
        check(test[0] == "auto", "unknown test")
        return check_test(case, test, stats)
    b, d, holes, A, vs, _ = case
    n, D, W = forms(A)
    W.append(add(*[(-1 if i < 3 else 1, f) for i, f in enumerate(W[:6])]))
    parts = list(cell_parts(vs))
    check(len(test) == len(parts) + 1, "tree coverage")

    def item(j):
        check(type(j) is int and 0 <= j < len(W), "sign index")
        return W[j]

    def mixture(terms, s):
        check(terms and all(type(a) is int and a > 0 for _, a in terms), "sign weights")
        return collect(add(*[(s * a, item(j)) for j, a in terms]), n)

    def products(terms):
        check(all(type(q) is int and q > 0 for _, _, q in terms), "product weights")
        return [(q, mul(item(i), item(j), n)) for i, j, q in terms]

    def rec(u, v):
        tag = u[0]
        if tag in ("p", "order", "sign"):
            return check_test((b, d, holes, A, v, ()), u, stats)
        stats[tag] += 1
        if tag == "split":
            _, (i, j), l, r = u
            check(0 <= i < j < len(v), "bisect edge")
            md = tuple((a + b) / 2 for a, b in zip(v[i], v[j]))

            def child(k):
                return tuple(md if m == k else z for m, z in enumerate(v))

            return rec(l, child(i)) + rec(r, child(j))
        if tag == "combo":
            _, order, pos, neg = u
            return sign_test(mixture(pos, 1), n, v, order) + sign_test(
                mixture(neg, -1), n, v, order
            )
        if tag == "orderdis":
            _, order, p, terms = u
            check(type(p) is int and p > 0, "gap factor")
            f = collect(add((p, D), (-1, add(*products(terms)))), n)
            return sign_test(f, n, v, order, True)
        check(tag in ("slope", "slopedis", "small", "smalldis"), "unknown tag")
        _, order, p, u, edge, terms = u
        check(type(p) is int and p > 0, "positive gap factor")
        direction(A, d, holes, u)
        (gap, delta), (S2, rhs) = derivative(A, u, edge, n)
        check(gap == D, "gap expansion")
        f = collect(add((p, D), (1, delta), (-1, add(*products(terms)))), n)
        if tag.startswith("small"):
            g = collect(add((2048, f), (189 * p, S2), (192, rhs)), n)
        else:
            g = collect(add((512, f), (63 * p, S2), (64, rhs)), n)
        return sum(sign_test(h, n, v, order, tag.endswith("dis")) for h in (f, g))

    return sum(rec(u, v) for u, v in zip(test[1:], parts))


def worker(task):
    j, case, test = task
    stats = Counter()
    try:
        count = verify(case, test, stats)
    except Exception as exc:
        raise ArithmeticError(("representative", j)) from exc
    return j, count, stats


def main():
    parser = ArgumentParser()
    parser.add_argument("-j", type=int, default=1, help="verification processes")
    args = parser.parse_args()
    path = Path(__file__).with_name("plucker2tenlast.txt")
    tests = [literal_eval(line) for line in path.read_text().splitlines()]
    stats = Counter()
    cases = list(catalog(stats))
    print("Enumeration", dict(stats), flush=True)
    check(len(cases) == len(tests) == 505, "representative count")
    jobs = [(j, case, test) for j, (case, test) in enumerate(zip(cases, tests))]
    totals = Counter()
    with Pool(args.j) as pool:
        for j, count, st in pool.imap_unordered(worker, jobs):
            totals.update(st)
            totals["terminals"] += count
    print("Checks", dict(totals))


if __name__ == "__main__":
    main()

"""Exact decision on the last coordinate of each reduced seven.py map.

Default tests a fixed rational six-tuple on every retained chart. Supply
--chart SUPPORT SIGN 0 --base ... to test another fiber. Use 'inf' for a
projective pole. No inference between tested fibers. Coefficients low to high.
"""

import runpy
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from io import StringIO
from itertools import pairwise
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / "seven.py"))
pairs, ts, faces = P["pairs"], P["ts"], P["faces"]
V = range(6)


def retained():
    A = runpy.run_path(str(HERE / "seven_audit.py"))
    with redirect_stdout(StringIO()):
        forms = A["support_audit"]()
        reps = A["sign_audit"](forms)
        reduced = A["compress"](forms, reps)
        return set(A["compare_program"](reps, reduced))


def trim(p):
    p = list(map(Q, p))
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def scale(p, x):
    return trim(a * x for a in p)


def add(*ps):
    p = [Q(0)] * max(map(len, ps))
    for h in ps:
        for i, c in enumerate(h):
            p[i] += c
    return trim(p)


def mul(p, q):
    r = [Q(0)] * (len(p) + len(q))
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            r[i + j] += c * d
    return trim(r)


def sq(p):
    return mul(p, p)


def der(p):
    return trim(i * p[i] for i in range(1, len(p)))


def ev(p, t):
    z = Q(0)
    for a in reversed(p):
        z = z * t + a
    return z


def rem(p, q):
    assert q
    while len(p) >= len(q):
        p = add(p, (Q(0),) * (len(p) - len(q)) + scale(q, -p[-1] / q[-1]))
    return p


def sign(x):
    return (x > 0) - (x < 0)


def variations(S, x):
    s = list(filter(None, (sign(ev(p, x)) for p in S)))
    return sum(a != b for a, b in pairwise(s))


def chain(p, q):
    # Sturm-Tarski query from the signed polynomial remainder chain of p,p'q
    S = [p]
    r = rem(mul(der(p), q), p)
    while r:
        S.append(r)
        r = scale(rem(S[-2], S[-1]), -1)
    return S


def query(S, a, b):
    return variations(S, a) - variations(S, b)


def isolate(p):
    if len(p) <= 1:
        return
    M = Q(2 + ceil(max(abs(c / p[-1]) for c in p[:-1])))
    S = chain(p, (Q(1),))
    stack = [(-M, M, query(S, -M, M))]
    while stack:
        a, b, n = stack.pop()
        assert n >= 0 and ev(p, a) and ev(p, b)
        if n == 1:
            yield (p, a, b)
        elif n > 1:
            j = 2
            while not ev(p, m := a + (b - a) / j):
                j += 1
            k = query(S, a, m)
            stack += [(m, b, n - k), (a, m, k)]


def oracle(root):
    p, a, b = root

    @lru_cache(None)
    def at(q):
        if len(q) < 2:
            return sign(q[0]) if q else 0
        r = query(chain(p, q), a, b)
        assert abs(r) <= 1
        return r

    def near(q, d):
        c = 1
        while q and (s := at(q)) == 0:
            c *= d
            q = der(q)
        return c * s if q else 0

    return at, lambda q: near(q, -1), lambda q: near(q, 1)


def tests():
    p = trim([-2, 0, 1])
    z = trim([0, 1])
    roots = list(isolate(mul(sq(p), z)))
    assert len(roots) == 3
    for j, r in enumerate(roots):
        at, l, h = oracle(r)
        assert at(z) == j - 1 and at(p) == (-1 if j == 1 else 0)
        assert l(sq(p)) == h(sq(p)) == 1 and l(z) == (-1 if j < 2 else 1)
        assert h(p) == (-1 if j < 2 else 1)
    assert not list(isolate(trim([1, 0, 1])))
    assert len(list(isolate(sq(sq(z))))) == 1


def edge(i, j):
    return pairs.index(tuple(sorted((i, j))))


def pivot(F):
    for i in V:
        link = [t for t in F if i in ts[t]]
        if len(link) != 4:
            continue
        root = min(set(V) - {i})
        seen = {root}
        order = []
        for _ in range(4):
            for t in link:
                nodes = set(ts[t]) - {i}
                if len(seen & nodes) == 1:
                    order.append((t, min(seen & nodes), min(nodes - seen)))
                    seen.update(nodes)
                    break
        if len(seen) == 5:
            return i, root, order
    raise ArithmeticError("No pivot")


def spoke_data(c, base):
    _, F, A, *_ = c
    i, root, order = pivot(F)
    steps, rest = P["peel"]([t for t in F if i not in ts[t]])
    assert len(steps) == 4 and not rest
    free = [e for e in range(15) if i not in pairs[e] and e not in dict(steps).values()]
    assert len(free) == 6
    z = {e: P["phase"](t) for e, t in zip(free, base, strict=True)}

    def power(w, m):
        assert abs(m) == 1
        return w[0], m * w[1]

    for t, e in reversed(steps):
        w = (1, 0)
        for a in A[t]:
            if e != a:
                w = P["times"](w, power(z[a], -A[t][e] * A[t][a]))
        z[e] = w
    delta = {root: 1}
    z[edge(i, root)] = (1, 0)
    for t, j, k in order:
        a, b, d = edge(i, j), edge(i, k), edge(j, k)
        m = -A[t][b] * A[t][a]
        z[b] = P["times"](power(z[d], -A[t][b] * A[t][d]), power(z[a], m))
        delta[k] = m * delta[j]
    v = [trim([z[e][0]]) for e in range(15)]
    for j, exponent in delta.items():
        e = edge(i, j)
        v[e] = trim([z[e][0], -exponent * z[e][1]])
    assert all(x * x + y * y == 1 for x, y in z.values()) and len(z) == 15
    return i, v


def cycle(words, v):
    a = []
    for s, w in words:
        p = (Q(s),)
        for e in w:
            p = mul(p, v[e])
        a.append(p)
    return add(*a)


def data(c, base):
    _, F, _, _, unused, *_ = c
    star = not unused
    if star:
        i, v = spoke_data(c, base)
    else:
        e = unused[0]
        i = pairs[e][0]
        u = P["evaluate"](
            c, base[: 7 - len(unused)] + (Q(0),) + base[7 - len(unused) :]
        )
        v = [trim([x]) for x in u]
        v[e] = trim([0, 1])
    D = trim([1, 0, 1]) if star else trim([1])
    det = []
    for t, (a, b, d) in enumerate(faces):
        q = D if star and i in ts[t] else (Q(1),)
        det.append(
            add(
                q,
                scale(mul(mul(v[a], v[b]), v[d]), 2),
                *(
                    scale(mul(sq(v[e]), q if i not in pairs[e] else (Q(1),)), -1)
                    for e in (a, b, d)
                ),
            )
        )
    assert all(not det[t] for t in F) and all(len(p) <= 3 for p in det)
    assert sum(len(p) > 1 for p in det) <= (6 if star else 4)
    x = [scale(cycle(w, v), 2) for w in P["cycles"]["PENTA"]]
    u = [cycle(w, v) for w in P["cycles"]["HEXA"]]
    assert len(x[i]) <= 1 and all(len(p) <= (3 if star else 2) for p in x + u)
    if not x[i]:
        return None
    s = sign(x[i][0])
    x = [scale(p, s) for p in x]
    u = [scale(p, s) for p in u]
    L = add(
        sq(u[i]), *(scale(mul(x[j], sq(v[edge(i, j)])), x[i][0]) for j in V if i != j)
    )
    x[i] = mul(x[i], D)
    H = list(map(add, x, u))
    S = add(*x)
    stationary = add(scale(mul(der(S), L), 2), scale(mul(S, der(L)), -1))
    assert len(stationary) <= (5 if star else 2)
    assert len(L) <= (5 if star else 3)
    gap = add(sq(S), scale(L, -16))
    hgap = [add(L, scale(sq(a), -1)) for a in H]
    # Degrees for the homogeneous evaluation at infinity.
    signed = [(p, 2 if i in ts[t] else 0) for t, p in enumerate(det)]
    signed += [(p, 2) for p in x + H] + [(p, 4) for p in [L, gap, *hgap]]

    def passes(at):
        return (
            all(at(p) <= 0 for p in det)
            and all(at(p) > 0 for p in x)
            and at(L) > 0
            and at(gap) > 0
            and all(at(a) < 0 or at(b) > 0 for a, b in zip(H, hgap))
        )

    pole = False
    if star:
        # Evaluate homogeneous forms individually, even on degree drops.
        def top(p, d):
            assert len(p) <= d + 1
            return sign(p[d]) if len(p) > d else 0

        vals = [top(p, d) for p, d in signed]
        pole = (
            max(vals[:20]) <= 0
            and min(vals[20:26]) > 0
            and min(vals[32:34]) > 0
            and all(a < 0 or b > 0 for a, b in zip(vals[26:32], vals[34:]))
        )
    else:
        for t in (Q(-2), Q(2, 3)):
            assert P["test"]([ev(p, t) for p in v]) == passes(
                lambda p, t=t: sign(ev(p, t))
            )
    return [*det, stationary], [p for p, _ in signed], passes, pole


def solve(c, base, stats):
    obj = data(c, base)
    stats["fibers"] += 1
    if obj is None:
        stats["zero pivot"] += 1
        return None
    primary, polys, passes, pole = obj
    if pole:
        return "pole"
    if passes(lambda p: sign(ev(p, Q(0)))):
        return "0"
    seen = set()
    for k, group in enumerate((primary, polys)):
        for p in group:
            if len(p) < 2 or (h := scale(p, 1 / p[-1])) in seen:
                continue
            seen.add(h)
            for r in isolate(h):
                stats[("primary roots", "additional roots")[k]] += 1
                for tag, sgn in zip(("at", "left", "right"), oracle(r)):
                    stats["sign tests"] += 1
                    if passes(sgn):
                        return tag, r
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--chart", type=int, nargs=3)
    parser.add_argument(
        "--base",
        type=lambda s: None if s == "inf" else Q(s),
        nargs=6,
        default=tuple(
            Q(a, b) for a, b in zip([1, -2, 3, 4, -5, 6], [4, 5, 7, 3, 9, 11])
        ),
    )
    args = parser.parse_args()
    tests()
    keys = retained()
    if args.chart is not None:
        if tuple(args.chart) not in keys:
            parser.error("chart not in retained set")
        keys = {tuple(args.chart)}
    stat = Counter()
    counts = Counter()
    print("Six base inputs", args.base, flush=True)
    for c in P["charts"]():
        if c[0] not in keys:
            continue
        counts[len(c[4])] += 1
        result = solve(c, tuple(args.base), stat)
        if result is not None:
            print(c[0], "PASS", result)
        else:
            stat["excluded"] += 1
    assert sum(counts.values()) == len(keys)
    print("Charts by number of unused edges", sorted(counts.items()))
    print("Complete one-dimensional checks", sorted(stat.items()))

"""Numerical discovery for plucker2tenlast.py, optional NumPy and SciPy.

Give a representative number. This searches from scratch, using sampled
signs, products, directional derivatives, then adaptive edge subdivision.
Option --guide reuses archived vertex orders and split edges. Linear
programming proposes rational data, which are always checked exactly.
The original search used successive passes and budgets. A new run can
recover different witnesses or run out of proposals on a piece. The
independent checker needs neither library nor successful rediscovery.
"""

import collections
import sys
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, lcm
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2cells import powers
from plucker2eleven_check import (
    HEXA,
    PENTA,
    add,
    cell_parts,
    check,
    collect,
    components,
    forms,
    mul,
    pairs,
)
from plucker2eleven_find import proposals
from plucker2tenlast import catalog, verify


def matrix(n, H, v, p, dis, J=48):
    """Approximate Bernstein coordinates on a common harmonic basis."""
    den = lcm(*(x.denominator for u in v for x in u))
    N = den * n * 8
    V = [tuple(int(x * den) for x in u) + (den,) for u in v]
    prim = V[p[0]]
    delta = [tuple(x - y for x, y in zip(V[a], prim)) for a in p[1:]]
    A = {}
    for j, f in enumerate(H):
        for e, c in f.items():
            k = tuple(8 * sum(s * x for s, x in zip(e, row)) for row in delta)
            r = sum(s * x for s, x in zip(e, prim))
            if k not in A:
                A[k] = np.zeros(len(H), complex)
            A[k][j] += c * np.exp((1j * np.pi * 8 * r) / N)
    vec = np.vstack(list(A.values()))
    old = list(A)
    fac = []
    for f in range(2):
        g = gcd(*(abs(x[0]) for x in old)) or N
        if g >= 2 * N:
            g = gcd(g, N)
        d = max(abs(x[0]) for x in old) // g
        if (
            d > 40
            or d * d * len(old) > 1000000
            or (f == 1 and (2 * d + 1) * (2 * fac[0][0] + 1) * len(H) > 128000)
        ):
            raise OverflowError((d, len(old)))
        mp = {}
        row = []
        col = []
        values = []
        for l, e in enumerate(old):
            for k, terms in powers(d, e[0] // g):
                step = k * (g // 2)
                r = tuple(x - step for x in e[1:])
                x = mp.setdefault(r, len(mp))
                val = np.exp(1j * np.pi * step / N)
                for t, w in terms:
                    row.append(x * (2 * d + 1) + t)
                    col.append(l)
                    values.append(val * (w / comb(2 * d, t)))
        R = coo_matrix(
            (values, (row, col)), shape=(len(mp) * (2 * d + 1), len(old))
        ).tocsr()
        fac.append((d, g))

        if f == 0:
            vec = (R @ vec).reshape(len(mp), 2 * d + 1, -1)
            old = list(mp)
            if not dis:
                continue
            vec *= np.exp(1j * np.pi / N * np.array([x for x, y in old]))[:, None, None]
            old = [(y - x, -x) for x, y in old]
        else:
            ks = np.array(list(mp))[:, 0] * np.pi / N
            col = 1 + 0j * ks
            ts = np.zeros((J + 1, len(mp)), complex)
            for y in range(J):
                for r in range(y, J + 1):
                    ts[r] += col * comb(r, y)
                col *= 0.5j * ks / (J - y)
            terminal = np.r_[ts, ts.conj() * np.exp(1j * ks)]
            out = []
            for j in range(vec.shape[1]):
                a = (R @ vec[:, j, :]).reshape(len(mp), 2 * d + 1, -1)
                b = terminal @ a.reshape(len(mp), -1)
                out.append(b.real.reshape(-1, len(H)))
            return np.vstack(out)


def coarse(Z):
    # Z matrix with columns all to be combined into a nonnegative polynomial.
    T = np.max(np.abs(Z), 1)
    H = Z[T > 8.0e-7] / T[T > 8.0e-7, None]
    N = H.shape[1]
    for j in np.where(H.min(0) >= -1.0e-8)[0]:
        yield tuple(int(j == k) for k in range(N))
    # lp, max margin.
    mask = H.min(1) < -1.0e-10
    R = H[mask]
    if not R.size:
        return
    sel = set(np.argmin(R, axis=0))

    def enrich(y):
        sel.update(np.argsort(y)[:70])
        sel.update(np.where(y < -1.0e-6)[0][:: max(1, (y < -1.0e-6).sum() // 40)])

    for j in range(22):
        K = R[sorted(sel)]
        opt = linprog(
            np.r_[np.zeros(N), -1.0],
            A_ub=np.c_[-K, np.ones(len(K))],
            b_ub=np.zeros(len(K)),
            A_eq=[np.r_[np.ones(N), 0.0]],
            b_eq=[1.0],
        )
        if not opt.success or opt.x[-1] < -1.0e-7:
            return
        x = opt.x[:-1]
        y = R @ x
        if y.min() >= opt.x[-1] - 2e-8:
            break
        enrich(y)
    if y.min() < -1.0e-7:
        return

    def rat(x):
        trials = set()
        for t in (
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            14,
            15,
            16,
            18,
            20,
            24,
            26,
            30,
            32,
            36,
            40,
            48,
            64,
            100,
            128,
            256,
            512,
            1024,
            4096,
            10000,
            100000,
            1000000,
        ):
            w = x * t / np.max(x)
            for y in (np.rint(w), np.ceil(w - 1.0e-8)):
                if y.sum() and np.min(R @ y) >= -1e-8 * y.max():
                    item = tuple(map(int, y))
                    if item not in trials:
                        trials.add(item)
                        yield item
                    break
            if len(trials) >= 2:
                return

    yield from rat(x)
    for j in range(5):
        opt = linprog(
            np.ones(N),
            A_ub=-R[sorted(sel)],
            b_ub=-np.ones(len(sel)) * max(1.0e-5, x.min()),
            bounds=[(0, 1)] * N,
        )
        if not opt.success:
            return
        z = opt.x
        y = R @ z
        if y.min() >= -1.0e-9:
            yield from rat(z)
            break
        enrich(y)


def formn(A):
    n, D, W = forms(A)
    W.append(add(*[(-1 if i < 3 else 1, x) for i, x in enumerate(W[:6])]))
    return n, D, W


def getproducts(n, W, D, lim):
    # Packed convolution of frequency triples.
    step = 256
    assert 2 * n <= step
    unpacked = {}

    def pack(e):
        i, j, k, b = e
        assert abs(i) < 64 and abs(j) < 64 and abs(k) < 64 and 0 <= b < n
        return ((i * step + j) * step + k) * step + b

    def unpack(q):
        if q not in unpacked:
            t, a = divmod(q, step)
            uv, k = divmod(t + 128, step)
            i, j = divmod(uv + 128, step)
            unpacked[q] = ((i, j - 128, k - 128, a % n), 1 if a < n else -1)
        return unpacked[q]

    U = [[(pack(e), c) for e, c in p.items()] for p in W[:lim]]
    H = [D]
    for i, j in combinations(range(lim), 2):
        buf = collections.defaultdict(int)
        for a, u in U[i]:
            for b, z in U[j]:
                buf[a + b] += u * z
        h = collections.defaultdict(int)
        for q, x in buf.items():
            if x:
                e, s = unpack(q)
                h[e] += s * x
        H.append(collect(h, n))
    return H


def grads(c, n, D, W):
    _b, _d, _h, A, _vs, _ = c
    S = add(*[(1, w) for w in W[:6]])
    F = collect(mul(S, S, n), n)

    def part(P, j):
        return collect(
            {
                e[:-1] + ((e[-1] + n // 2) % n,): a
                * e[j]
                * (-1 if e[-1] >= n // 2 else 1)
                for e, a in P.items()
            },
            n,
        )

    def edge():
        n, G, form = components(A)
        H = add((4, form(HEXA[0])))

        def der(words, scale):
            return add((scale, form([(s, m) for s, m in words if 0 in m])))

        Xp = [der(a, 16) for a in PENTA]
        assert not Xp[0] and not Xp[1]
        Hp = der(HEXA[0], 4)
        Sp = add(*[(1, w) for w in Xp])
        Fp = add((2, mul(S, Sp, n)))
        Bp = add(
            (8, W[1]),
            *[(1, mul(Xp[j], mul(G[j - 1], G[j - 1], n), n)) for j in range(2, 6)],
        )
        Dp = add((32, mul(H, Hp, n)), (4, mul(W[0], Bp, n)), (-1, Fp))
        return (collect(Dp, n), collect(Fp, n))

    return F, [(part(D, j), part(F, j)) for j in range(3)] + [edge()]


def dirs(A, d, h):
    rows = []
    for e, (i, j) in enumerate(pairs):
        if j < 3:
            rows.append([Q(k == e) for k in range(15)])
    for T in combinations(range(6), 3):
        key = [q for q in T if q < 3]
        if len(key) > 1 or (not key and not d):
            continue
        if key and (key[0], 9 - sum(T) + key[0]) in h:
            continue
        i, j, k = T
        ids = list(map(pairs.index, ((i, j), (i, k), (j, k))))
        for a, b in product((-1, 1), repeat=2):
            row = list(zip((a, b, a * b), ids))
            if all(
                sum(s * A[e][m] for s, e in row) == int(m == len(A[0]) - 1)
                for m in range(len(A[0]))
            ):
                break
        else:
            raise ArithmeticError(("missing plane", T))
        r = [Q(0)] * 15
        for s, e in row:
            r[e] = Q(s)
        rows.append(r)
    pivot = {}
    for r in rows:
        for j, u in pivot.items():
            r = [x - r[j] * y for x, y in zip(r, u)]
        if any(r):
            k = next(k for k, x in enumerate(r) if x)
            r = [x / r[k] for x in r]
            pivot = {j: [x - z[k] * y for x, y in zip(z, r)] for j, z in pivot.items()}
            pivot[k] = r
    out = []
    for k in range(15):
        if k in pivot:
            continue
        z = [-pivot[j][k] if j in pivot else Q(k == j) for j in range(15)]
        den = lcm(*(x.denominator for x in z))
        out.append(tuple(int(x * den) for x in z))
    return tuple(out)


def rays(A, d, h):
    rows = []
    for e, (i, j) in enumerate(pairs):
        if j < 3:
            rows.append([Q(k == e) for k in range(15)])
    for T in combinations(range(6), 3):
        key = [q for q in T if q < 3]
        if len(key) > 1 or (not key and not d):
            continue
        if key and (key[0], 9 - sum(T) + key[0]) in h:
            continue
        i, j, k = T
        ids = list(map(pairs.index, ((i, j), (i, k), (j, k))))
        for a, b in product((-1, 1), repeat=2):
            row = list(zip((a, b, a * b), ids))
            if all(
                sum(s * A[e][m] for s, e in row) == int(m == len(A[0]) - 1)
                for m in range(len(A[0]))
            ):
                break
        else:
            raise ArithmeticError(("missing plane", T))
        r = [Q(0)] * 15
        for s, e in row:
            r[e] = Q(s)
        rows.append(r)
    return rows


def downhill(A, d, h):
    rows = rays(A, d, h)
    pivot = {}
    for i, g in enumerate(rows):
        r = g + [Q(-int(i == k)) for k in range(len(rows))]
        for j, u in pivot.items():
            r = [x - r[j] * y for x, y in zip(r, u)]
        if any(r[:15]):
            k = next(k for k, x in enumerate(r[:15]) if x)
            r = [x / r[k] for x in r]
            pivot = {j: [x - z[k] * y for x, y in zip(z, r)] for j, z in pivot.items()}
            pivot[k] = r
        else:
            raise OverflowError("dependent")
    out = []
    for k in range(3, len(rows)):
        u = [pivot[j][15 + k] if j in pivot else Q(0) for j in range(15)]
        den = lcm(*(x.denominator for x in u))
        vec = tuple(int(x * den) for x in u)
        assert all(
            sum(x * y for x, y in zip(v, vec)) == -den * int(i == k)
            for i, v in enumerate(rows)
        )
        out.append(vec)
    return out


def tangents(n, A, d, h):
    vel = list(dirs(A, d, h)) + downhill(A, d, h)
    V = [list(r[:-1]) + list(map(Q, s)) + [r[-1]] for r, s in zip(A, zip(*vel))]
    m, G, form = components(V)
    check(m == n, "scale")

    def reduce(f):
        M = collections.defaultdict(lambda: [0] * (len(vel) + 1))
        for e, z in f.items():
            u = M[e[:3] + (e[-1],)]
            u[0] += z
            for i, k in enumerate(e[3:-1]):
                u[i + 1] += k * z
        f = [{} for j in range(1 + len(vel))]
        for k, V in M.items():
            z, t = divmod(k[-1] + n // 2, n)
            for j, x in enumerate(V):
                if x:
                    f[j][k if not j else k[:3] + (t,)] = x if not j or not z else -x
        return [collect(f1, n) for f1 in f]

    def prod(X, Y):
        return [collect(mul(X[0], Y[0], n), n)] + [
            collect(add((1, mul(X[0], y, n)), (1, mul(x, Y[0], n))), n)
            for x, y in zip(X[1:], Y[1:])
        ]

    def plus(*Z):
        return [
            add(*[(c, x) for (c, _), x in zip(Z, q)]) for q in zip(*(t for c, t in Z))
        ]

    X = [reduce(add((16, form(u)))) for u in PENTA]
    U = reduce(add((4, form(HEXA[0]))))
    S = plus(*[(1, x) for x in X])
    L = plus(*[(1, prod(x, reduce(mul(g, g, n)))) for x, g in zip(X[1:], G)])
    F = prod(S, S)
    D = plus((16, prod(U, U)), (4, prod(X[0], L)), (-1, F))
    return D[0], F[0], list(zip(D[1:], F[1:]))


def optimize(U, K):
    col = U[:, 2 : 2 + 2 * K : 2]
    dcol = U[:, 3 : 2 + 2 * K : 2]
    W = U[:, 2 + 2 * K :]
    Z = np.vstack(
        [
            np.c_[U[:, 0], col, -W],
            np.c_[U[:, 0] + U[:, 1] * 189 / 2048, col + dcol * 3 / 32, -W],
        ]
    )
    R = Z[np.max(abs(Z), 1) > 5.0e-5, :]
    R /= np.max(abs(R), 1)[:, None]
    q = R.shape[1] - 7
    sel = set(np.argmin(R, axis=0))
    sel.update(np.argsort(R[:, 0])[:100])
    bds = [(-50, 50)] * 6 + [(0, 120)] * q
    for j in range(35):
        M = R[sorted(sel)]
        opt = linprog(
            np.r_[np.zeros(6 + q), -1.0],
            A_ub=np.c_[-M[:, 1:], np.ones(len(M))],
            b_ub=M[:, 0],
            bounds=bds + [(None, 1.0)],
        )
        if not opt.success or opt.x[-1] < -3.0e-7:
            return
        x = opt.x[:-1]
        y = R[:, 0] + R[:, 1:] @ x
        if y.min() >= opt.x[-1] - 1e-8:
            break
        sel.update(np.argsort(y)[:50])
    if y.min() < -1.0e-6:
        return
    # maximize mean slack against binding rows.
    X = [x]
    for margin in [0.25, 0.001, 0.0]:
        for j in range(20):
            M = R[sorted(sel)]
            tol = max(0, y.min()) * 0.06 + margin
            B = M[:, 0] - tol
            opt = linprog(
                np.r_[np.zeros(6), np.ones(q)], A_ub=-M[:, 1:], b_ub=B, bounds=bds
            )
            if not opt.success:
                break
            y1 = R[:, 0] + R[:, 1:] @ opt.x
            if y1.min() >= tol - 1.0e-8:
                X.insert(0, opt.x)
                break
            sel.update(np.argsort(y1)[:50])
    for x in X:
        for den in [
            1,
            2,
            3,
            4,
            5,
            6,
            8,
            9,
            12,
            16,
            20,
            24,
            32,
            64,
            128,
            256,
            512,
            1024,
            2048,
            4096,
            8192,
            65536,
            1000000,
            10000000,
            100000000,
            1000000000,
            100000000000,
        ]:
            v1 = tuple(map(int, np.rint(den * x)))
            if (
                min(v1[6:]) >= 0
                and (R[:, 0] + R[:, 1:] @ (np.array(v1) / den)).min() >= -2.0e-8
            ):
                yield den, v1
                if den > 500:
                    break


def orderlist(n, H, v):
    # potential angular frequencies
    den = lcm(*(x.denominator for u in v for x in u))
    geom = np.array([[int(x * den) for x in u] for u in v], dtype=np.int64)
    freq = np.array(list({e[:-1] for h in H for e in h}), dtype=np.int64)
    evals = 8 * (geom @ freq.T)
    N = 8 * den * n

    def deg(t, L=0, g=0):
        q = gcd(g, int(np.gcd.reduce(t)))
        q = q or N
        if q >= 2 * N:
            q = gcd(q, N)
        return (L + int(np.max(abs(t)))) // q, q

    out = []
    for i, j in combinations(range(4), 2):
        k, l = sorted({0, 1, 2, 3} - {i, j})
        d, g = deg(evals[i] - evals[j])
        e, _h = deg(evals[k] - evals[l])
        if d <= e:
            out.append(((2 * d + 1) * (2 * e + 1), True, (i, j, k, l)))
        for m, b in [(k, l), (l, k)]:
            a, _z = deg(evals[m] - (evals[i] + evals[j]) // 2, d * g // 2, g // 2)
            out.append(((2 * d + 1) * (2 * a + 1), False, (i, j, m, b)))
    return sorted(out)


def subdiv(v, i, j):
    m = tuple((x + y) / 2 for x, y in zip(v[i], v[j]))

    def child(k):
        return tuple(m if r == k else e for r, e in enumerate(v))

    return child(i), child(j)


def splits(n, H, A, v):
    score = np.array(v, float) @ np.array(A, float)[:, :-1].T

    def cost(ij):
        a, b = subdiv(v, *ij)
        s0, s1 = [orderlist(n, H, m)[0][0] for m in (a, b)]
        length = np.linalg.norm(score[ij[0]] - score[ij[1]])
        return (s0 + s1) ** 0.4 / length

    return sorted(combinations(range(len(v)), 2), key=cost)


def search(index, guide=False, depth=2):
    c = next(item for j, item in enumerate(catalog()) if j == index)
    b, d, h, A, vs, _ = c
    np.random.seed(index + 4873)
    try:
        verify(c, ("auto",), Counter())
        return ("auto",)
    except ArithmeticError:
        pass
    n, D, W = formn(A)

    @lru_cache(None)
    def data():
        F, G = grads(c, n, D, W)
        M, N, P = tangents(n, A, d, h)
        check(D == M and F == N, "gradient values")
        GH = P[:5] + [G[-1]] + P[5:]
        H = [D, F] + [l for h0 in GH for l in h0]
        V = list(dirs(A, d, h)) + downhill(A, d, h)
        return GH, H, V

    @lru_cache(None)
    def products():
        return getproducts(n, W, D, 12)[1:]

    def candidates(v, rule):
        kind = rule[0] if rule else None
        if kind in (None, "p", "sign", "order"):
            yield from proposals(v, A)
            yield ("p",)
        if kind in (None, "combo"):
            for m, dis, p in orderlist(n, W, v)[:4]:
                if dis:
                    continue
                if rule:
                    p = rule[1]
                try:
                    Z = matrix(n, W, v, p, False)
                except OverflowError:
                    continue
                ss = []
                for s in (1, -1):
                    ss.append(
                        [
                            tuple((i, a) for i, a in enumerate(t) if a)
                            for t in coarse(s * Z)
                        ]
                    )
                for a in ss[0][:4]:
                    for b0 in ss[1][:4]:
                        yield ("combo", p, a, b0)
                if rule:
                    break
        if kind == "order":
            from plucker2eleven_find import matrix as prod_matrix
            from plucker2eleven_find import matrix_lp

            keys, coeff, _ = prod_matrix(A, v, rule[1], lim=12, J=46)
            _, terms = matrix_lp(keys, coeff)
            if terms is not None:
                yield ("order", rule[1], tuple((i, l, str(q)) for i, l, q in terms))
        GH, H, V = data()
        positions = orderlist(n, H, v)[:5]
        if kind in ("slope", "slopedis", "small", "smalldis"):
            positions = [(0, kind.endswith("dis"), rule[1])]
        for m, dis, p in positions:
            if m > 2800:
                continue
            for with_products in (False, True):
                polynomials = H + products() if with_products else H
                try:
                    U = matrix(n, polynomials, v, p, dis)
                except OverflowError:
                    continue
                for den, x in optimize(U, len(GH)):
                    coef = x[:13]
                    weights = x[13:]
                    terms = tuple(
                        (i, l, q)
                        for q, (i, l) in zip(weights, combinations(range(12), 2))
                        if q
                    )
                    u = tuple(
                        sum(w * y for w, y in zip(row, coef[:5] + coef[6:]))
                        for row in zip(*V)
                    )
                    yield ("smalldis" if dis else "small", p, den, u, coef[5], terms)

    def rec(v, rule, t):
        if not rule or rule[0] != "split":
            for trial in candidates(v, rule):
                try:
                    verify((b, d, h, A, v, ()), ("tree", trial), Counter())
                    return trial
                except ArithmeticError:
                    continue
        if rule and rule[0] == "split":
            edge = rule[1]
            children = rule[2:]
        elif t < depth:
            edge = splits(n, [D], A, v)[0]
            children = (None, None)
        else:
            return None
        return ("split", edge) + tuple(
            rec(z, r, t + 1) for z, r in zip(subdiv(v, *edge), children)
        )

    tree = list(cell_parts(vs))
    hints = [None] * len(tree)
    if guide:
        path = Path(__file__).with_name("plucker2tenlast.txt")
        hints = literal_eval(path.read_text().splitlines()[index])[1:]
    ans = ("tree",) + tuple(rec(v, hint, 0) for v, hint in zip(tree, hints))
    if "None" not in str(ans):
        verify(c, ans, Counter())
    return ans


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("index", type=int, nargs="?", default=6)
    ap.add_argument("--guide", action="store_true")
    ap.add_argument("--depth", type=int, default=2)
    args = ap.parse_args()
    print(search(args.index, args.guide, args.depth))

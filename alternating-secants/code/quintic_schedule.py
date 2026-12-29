#!/usr/bin/env python3
"""Finite arithmetic for the signed degree-five schedule in quintic.tex.

Use --jobs to list the required minor orders and counts. Use --verify EXE to
rerun every signed test. The separate 26 trace tests are in quintic.py.
All tuples after the first cut use the order (x, y, A, B, b, C, c, ...).
Here x and y count free full frames and carriers. Each older tag after A
has both a full count (uppercase) and a carrier count (lowercase).
"""
from collections import Counter
from functools import cache, lru_cache
import sys

from quintic import ROOT, M, diff, execute, full, partial

if not __debug__:
    raise RuntimeError("Run without -O")

L = 15625
PERIOD = 5*L
START = 1975
SIGNS = (-1, 0, 1, 2, 3)


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def nearest(x, r, p):
    """Closest integer to x/L in residue r modulo p."""
    return r + p*((x-r*L+p*L//2)//(p*L))


def d(n):
    return 5*n-24


def g(n):
    return 4*n-15


@lru_cache(256)
def R(n, h):
    return diff(M, n, h) if h < 5 else 625*(n-20)


@lru_cache(256)
def P(n):
    """Scaled by L."""
    return exact(L*M(n)-9576, d(n))


@lru_cache(256)
def Y(n):
    return partial(n-5)


@lru_cache(256)
def X(n):
    """Scaled by L."""
    return P(n) - L*(full(n-5)+Y(n))


def ordinary(n, s):
    assert s in (-1, 1)
    if n < 1920:
        return (M(n)+(s > 0)*(d(n)-1))//d(n)
    return P(n)//L + (s > 0)


def slack(n, s):
    return M(n)-d(n)*ordinary(n, s) if s in (-1, 1) else 0


@lru_cache(256)
def B(n, s):
    assert n >= 15 and s in (-1, 0, 1)
    if s:
        return ordinary(n, s)-full(n-5)-Y(n), Y(n), full(n-5)
    if n == 42:
        return 841, 1290, 2439
    candidates = []
    for delta in (-10, -5, 0, 5, 10):
        y = Y(n)+delta
        target = R(n, 1)-g(n)*y
        x = nearest(X(n), target*pow(d(n), -1, 25), 25)
        a = exact(target-d(n)*x, 25)
        if n < 100 and min(a, y, x) < 0:
            continue
        offset = x*L-X(n)
        score = 5*abs(offset)+abs(5*offset+4*delta*L)
        candidates.append((score, abs(delta), x, y, a))
    return min(candidates)[2:]


@lru_cache(256)
def provisional(n, h):
    assert h in (1, 2)
    y = diff(Y, n, h)
    offset = 0 if h == 1 else (11 if n % 5 == 4 else 12)
    x = nearest(diff(X, n, h)-L*offset, -g(n)*y, 5)
    return x, y


def fit(n):
    """Control the free counts of E at n+5 by changing x in C_2(n)."""
    b, c, _ = B(n, 0)
    x, y = provisional(n, 1)
    z, w = provisional(n, 2)
    lows, highs = [], []
    for s in (-1, 0, 1):
        xs, ys, _ = B(n+5, s)
        v = xs-b-z
        u = ys-c-y-w
        assert u >= 0
        lower = v-49+exact(4*u, 5)
        lows.append(lower+(x-lower) % 5)
        highs.append(v-(v-x) % 5)
    lo, hi = max(lows), min(highs)
    assert lo <= hi
    return max(lo, min(hi, x)) + (5 if n in (37, 42) else 0)


@lru_cache(256)
def C2(n):
    assert n >= 15
    x, y = provisional(n, 1)
    if n >= 25:
        x = fit(n)
    if n >= 20:
        b, c, _ = B(n-5, 0)
    else:
        b, c = nearest(X(n-5), 0, 1), max(Y(n-5), 0)
    raw = exact(R(n, 2)-d(n)*x-g(n)*y-25*b-20*c, 5)
    change = (2-raw) % 5 - 2
    if c+change < 0:
        change += 5
    return x, y, exact(raw-4*change, 5), b, c+change


@lru_cache(256)
def D3(n):
    assert n >= 15
    x, y = provisional(n, 2)
    if n < 20:
        W = exact(R(n, 3)-x*d(n)-y*g(n), 5)
        e = (-W) % 5
        f = exact(W-4*e, 5)
        return x, y, f//3, (f+1)//3, 0, (f+2)//3, e
    b, c = C2(n-5)[:2]
    raw = exact(R(n, 3)-d(n)*x-g(n)*y-50*b-40*c, 5)
    change = (2-raw) % 5 - 2
    return x, y, exact(raw-4*change, 5), b, c+change, b, c


def residual(parent, trace):
    assert len(parent) == len(trace)
    return tuple(x-y for x, y in zip(parent, trace)) + trace[:2]


def C(n, s):
    return C2(n) if s == 2 else residual(B(n, s), B(n-5, 0))


def D(n, s):
    return D3(n) if s == 3 else residual(C(n, s), C2(n-5))


def E(n, s):
    return residual(D(n, s), D3(n-5))


def weight(tags):
    return 5*(tags[0]+sum(tags[1::2])) + 4*sum(tags[2::2])


def gap(n, h, counts):
    x, y, *v = counts
    assert len(v) == 2*h-1 and min(counts) >= 0
    return R(n, h)-d(n)*x-g(n)*y-5*weight(v)


def normalize(n, s, counts):
    q, u, *v = counts
    old = gap(n, 4, counts)
    assert old == slack(n, s)
    if s in (-1, 1):
        assert s*old <= 0
        h = abs(old)//5
        j = (-h) % 5 if h >= 12 else 0
        a = (h-4*j)//5
        assert min(a, j) >= 0
        v[2] -= j*s
        v[0] -= a*s
        if v[0] < 0:
            idx = max((1, 3, 5), key=lambda i: v[i])
            v[idx] += v[0]
            v[0] = 0
        assert all(s*(x-y) >= 0 for x, y in zip(counts[2:], v))
    new = gap(n, 4, (q, u, *v))
    assert min(0, old) <= new <= max(0, old)
    return new, tuple(v)


def seed(q, u, z):
    W = exact(5000-76*q-65*u-z, 5)
    f = W//13
    f += (W-f+2) % 4 - 2
    c = exact(W-5*f, 4)
    v = (0, (f+2)//3, c//3, (f+1)//3, (c+1)//3, f//3, (c+2)//3)
    assert gap(20, 4, (q, u, *v)) == z
    return v


def share(x, weights):
    total = sum(weights)
    for y in weights:
        part = (2*y*x+total)//(2*total) if total else 0
        yield part
        total -= y
        x -= part
    assert x == 0


def bounds(K, w):
    hi = w*K//5
    return (w*K) % 4, hi-(hi-w*K) % 4


def propose(q, u, v, width):
    """Propose a partition. The caller checks sizes and sums independently."""
    K = 125-q-exact(4*u, 5)
    widths = [2]*(width//2) if width % 2 == 0 else [3]+[2]*((width-3)//2)
    F = v[0]+sum(v[1::2])
    lo, hi = map(sum, zip(*(bounds(K, w) for w in widths)))
    assert lo <= F <= hi
    for w in widths:
        l, h = bounds(K, w)
        lo -= l
        hi -= h
        want = l+4*((w*F-l*width+2*width)//(4*width))
        f = max(l, F-hi, min(h, F-lo, want))
        e = exact(K*w-5*f, 4)
        a, b, c, d0 = share(f, [v[0], *v[1::2]])
        x, y, z = share(e, v[2::2])
        part = (a, b, x, c, y, d0, z)
        yield w, part
        v = tuple(i-j for i, j in zip(v, part))
        width -= w
        F -= f


def record(n, h, counts, order):
    assert min(counts) >= 0 and len(counts) == 2*h+1
    x, y, a, *other = counts
    flat = [x, 0, y, a, 0, 0]
    for b, c in zip(other[::2], other[1::2]):
        flat.extend((b, 0, c))
    name = "-".join(map(str, ("q", n, h, *flat)))+".txt"
    return ROOT/name, n, h, flat, order


def fixed():
    for n in range(15, 20):
        for s in (-1, 0, 1):
            z = gap(n, 1, B(n, s))
            assert z == slack(n, s)
            yield record(n, 1, B(n, s), min(R(n, 1), R(n, 1)-z))
        for h, test in ((2, C2), (3, D3)):
            assert gap(n, h, test(n)) == 0
            yield record(n, h, test(n), R(n, h))
    for n in range(20, 25):
        for s in SIGNS:
            z = gap(n, 4, E(n, s))
            assert z == slack(n, s)
            yield record(n, 4, E(n, s), min(R(n, 4), R(n, 4)-z))


def terminal():
    seeds, top = set(), set()

    @cache
    def packets(q, u, tags, width):
        assert width >= 2 and min(tags) >= 0
        rest = list(tags)
        total = 0
        for w, v in propose(q, u, tags, width):
            assert w in (2, 3) and len(v) == 7 and min(v) >= 0
            assert 5*weight(v)+w*(5*q+4*u) == 625*w
            for j in range(7):
                rest[j] -= v[j]
            total += w
            top.add((q, u, w, v))
        assert total == width and rest == [0]*7

    for n in range(15, START+PERIOD):
        lower, upper = ordinary(n, -1), ordinary(n, 1)
        assert 1 <= lower <= upper <= lower+1 and lower*d(n) <= M(n) <= upper*d(n)
        if n >= 20:
            for s in SIGNS:
                if s != 3:
                    assert gap(n, 2, C(n, s)) == slack(n, s)
                assert gap(n, 3, D(n, s)) == slack(n, s)
        if n < 25:
            continue
        if n >= 30:
            assert diff(X, n, 3) == L and diff(Y, n, 3) == 30
        for s in SIGNS:
            counts = E(n, s)
            q, u = counts[:2]
            z, tags = normalize(n, s, counts)
            a = 50-q-exact(4*u, 5)
            assert a >= 1
            step = (a, 1, 30, 1, 30, 1, 30)
            if n >= START:
                eps = L*ordinary(n, s)-P(n) if s in (-1, 1) else 0
                assert 0 <= s*eps <= L
                new = E(n+PERIOD, s)
                assert new[:2] == counts[:2]
                assert new[2:] == tuple(x+L*y+eps*(i == 0)
                                        for i, (x, y) in enumerate(zip(counts[2:], step)))
            packets(q, u, step, 5)
            v = seed(q, u, z)
            seeds.add((q, u, z))
            t = min(max(0, (n-20)//5-17), *((x-y)//w for x, y, w in zip(tags, v, step)))
            assert t >= 0
            last = tuple(x-y-t*w for x, y, w in zip(tags, v, step))
            packets(q, u, last, n-20-5*t)
    print("Signed terminal seeds", len(seeds), "packets", len(top), file=sys.stderr)
    for q, u, z in sorted(seeds):
        yield record(20, 4, (q, u, *seed(q, u, z)), min(5000, 5000-z))
    for q, u, w, v in sorted(top):
        yield record(20+w, 5, (0, 0, *v, q, u), 625*w)


def inventory():
    jobs = {}
    for test in (fixed, terminal):
        for item in test():
            assert jobs.setdefault(item[0], item) == item
    print("Signed tests by level", sorted(Counter(x[2] for x in jobs.values()).items()), file=sys.stderr)
    return list(jobs.values())


if __name__ == "__main__":
    execute(inventory, __doc__)

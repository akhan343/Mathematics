"""Search the degree-four formats that need additional cuts.

Run this after middle4.py. The separate compact.py generator imports
solve4 for its nine degree-four endpoints in dimensions 22 through 26.
All searches produce data only, checked later by the Lean kernel.
"""
from functools import lru_cache
from itertools import product
from math import comb
import json

from forest import complement, key, opening
from middle4 import arms3, base3, cand, filename4, opts, prev
from middle5 import axes, cut, intervals, price, run3, save, stop, worked

ADDITIONAL = [
    (27, 188), (27, 189), (28, 211), (28, 212), (29, 235), (29, 236),
    (30, 261), (31, 289), (32, 318), (32, 319), (33, 349), (33, 350),
    (34, 383), (35, 418), (35, 419), (45, 903),
]


def small_jobs():
    for n in range(24, 27):
        m, d = comb(n, 4), 4*n-15
        for s in sorted({m//d, (m+d-1)//d}):
            yield n, s


@lru_cache(None)
def ordinary3(S):
    return stop(S) or base3(S) or run3(S)


def choices3(S):
    """Keep tangent spaces on the degree-three side.

    At most one star is sent to degree two. The variable y records
    paired faces. The inequalities for y are exactly the two ambient
    dimension constraints after removing free lines.
    """
    a, b, t, s, c, f, H = S
    for L in dict.fromkeys([*arms3(S), *axes(S)]):
        R, D, K = intervals(S, L)
        for j in range(min(s, 1)+1):
            m = R-j*b
            if m < 0:
                continue
            z = min(c, m//3)
            for l in dict.fromkeys([z, z-1, z-3, z//2, max(0, (m-K+2)//3)]):
                if not 0 <= l <= c:
                    continue
                yl, yu = max(0, m-K-3*l), min((c-l)//2, m-3*l)
                if yl > yu:
                    continue
                for y in dict.fromkeys([yl, yu]):
                    u = 0, j, l, 0, y
                    X, Y = cut(S, u, L)
                    yield L, u, X, Y


@lru_cache(None)
def close(S, limit):
    if price(S) <= limit and worked(key(S)):
        return 'num'


@lru_cache(None)
def peel3(S, limit, depth=5):
    if r := ordinary3(S):
        return r
    if price(S) <= 900 or not depth or S[1] < 5:
        return close(S, limit)
    ranked = []
    for L, u, X, Y in choices3(S):
        r = stop(Y)
        if not r and price(Y) > 850:
            continue
        score = (int(not r), price(X), u[1], u[4])
        ranked.append((score, L, u, X, Y))
    for _, L, u, X, Y in sorted(ranked)[:3]:
        if r := stop(Y) or close(Y, 850):
            if z := peel3(X, limit, depth-1):
                return [L, u, z, r]
    return close(S, limit)


@lru_cache(None)
def divide4(S, limit):
    if r := stop(S):
        return r
    a, b, A, B, c, f, H = S
    if price(S) <= 1200 and (r := close(S, limit)):
        return r
    if b < 5:
        return close(S, limit)
    # Try different axes for the repeated and truncated masks.
    extra = product(*[(2, 3, 4, b+3) for _ in H])
    for L in dict.fromkeys([*prev(S), *axes(S), *extra]):
        options = cand(S, L)
        for numeric in (False, True):
            for _, u in options[:12]:
                X, Y = cut(S, u, L)
                r = peel3(Y, limit) if numeric else ordinary3(Y)
                if r and (z := divide4(X, limit)):
                    return [L, u, z, r]
    return close(S, limit)


def separate_runs():
    # The first 28 identical groups are split into two runs. One cuts on
    # an occupied axis and the other cuts on an outside axis. Sending the
    # truncated copy outside also keeps the numerical leaves small.
    delta, tau, partition = -2, 24, 10
    _, _, _, S, T = opening(4, 26, 168, delta, tau, partition)
    L = (2, 24, 24)
    u = (12, 6, 0, 2, 0)
    X, Y = cut(S, u, L)
    left = [L, u, divide4(X, 1350), peel3(Y, 1600)]
    right = ['dual', peel3(complement(T), 1450)]
    if not (left[2] and left[3] and right[1]):
        raise RuntimeError('no certificate for (4, 26, 168)')
    return [delta, left, right, tau, partition]


def solve4(n, s):
    if (n, s) == (26, 168):
        return separate_runs()
    limit = 3000 if (n, s) == (33, 350) else 2300
    for _, tau, delta in sorted(opts(n, s)):
        A, B, C, S, T = opening(4, n, s, delta, tau)
        if any(T[4:6]) or any(S[4:6]):
            continue
        if r := peel3(complement(T), limit):
            if z := divide4(S, limit):
                return [delta, z, ['dual', r], tau]
    raise RuntimeError((n, s))


if __name__ == '__main__':
    for n, s in ADDITIONAL:
        path = filename4(n, s)
        path.parent.mkdir(parents=True, exist_ok=True)
        data = solve4(n, s)
        save(path, json.dumps(data, separators=(',', ':')) + '\n')
        print(path, flush=True)

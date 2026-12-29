#!/usr/bin/env python3
"""Exact examples. Phases are exponents of w=exp(i*pi/4), None means zero."""
from itertools import product
from math import isqrt


def require(ok):
    if not ok:
        raise ValueError('invalid construction')


def conj(x):
    return None if x is None else (-x) % 8


def scalar_product(x, y):
    """Coefficients at (1,w,w²,w³) of sum x_j conjugate(y_j), w⁴=-1."""
    out = [0]*4
    for u, v in zip(x, y, strict=True):
        if u is not None and v is not None:
            k = (u-v) % 8
            out[k % 4] += 1 if k < 4 else -1
    return out


def test(C):
    n = len(C)
    for i in range(n):
        require(len(C[i]) == n)
        for j in range(n):
            require((C[i][j] is None) == (i == j))
            require(C[i][j] == conj(C[j][i]))
            require(scalar_product(C[i], C[j]) == [(n-1)*(i == j), 0, 0, 0])


def two_circulant(a, b):
    d = len(a)
    require(a[0] is None and len(b) == d)
    for s in range(d):
        pair = a[s:] + a[:s] + b[s:] + b[:s]
        require(scalar_product(a+b, pair) == [(2*d-1)*(s == 0), 0, 0, 0])
    C = []
    for i in range(d):
        C.append([a[(j-i) % d] for j in range(d)]+[b[(j-i) % d] for j in range(d)])
    for i in range(d):
        C.append([conj(C[j][d+i]) for j in range(d)] +
                 [None if j == i else (a[(j-i) % d]+4) % 8 for j in range(d)])
    return C


def double(C):
    """Fallon and Iverson, beta=i for an input conference matrix."""
    n = len(C)
    top = [row+[2 if i == j else x for j, x in enumerate(row)]
           for i, row in enumerate(C)]
    bot = [[6 if i == j else x for j, x in enumerate(row)]+
           [None if i == j else (x+4) % 8 for j, x in enumerate(row)]
           for i, row in enumerate(C)]
    return top+bot


def paley(p, f=(0,)):
    """Use F_p[X]/(X^m + f[m-1] X^(m-1) + ... + f[0]); test inverses."""
    require(p > 2 and all(p % k for k in range(2, isqrt(p)+1)))
    m = len(f)
    require(m > 0)
    elems = list(product(range(p), repeat=m))
    q = p**m

    def mul(x, y):
        t = [0]*(2*m-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                t[i+j] += a*b
        for k in reversed(range(m, len(t))):
            for j, b in enumerate(f):
                t[k-m+j] -= t[k]*b
        return tuple(c % p for c in t[:m])

    one = (1,)+(0,)*(m-1)
    require(all(any(mul(x, y) == one for y in elems[1:]) for x in elems[1:]))
    squares = {mul(x, x) for x in elems[1:]}
    require(len(squares) == (q-1)//2)

    def entry(x, y):
        if x == y:
            return None
        v = tuple((a-b) % p for a, b in zip(x, y))
        return (0 if q % 4 == 1 else 2) + (0 if v in squares else 4)
    return [[None]+[0]*q]+[[0]+[entry(x, y) for y in elems] for x in elems]


if __name__ == '__main__':
    C = two_circulant([None, 1, 0, 7], [0, 7, 2, 5])
    test(C)
    print('d=4 eighth-root two-circulant and its conference square passed')
    for p, f in ([(p, (0,)) for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]] +
                 [(3, (1, 0)), (5, (2, 0)), (3, (1, 2, 0)), (7, (1, 0))]):
        C = paley(p, f)
        test(C)
        test(double(C))
        print('Paley and its double passed for q =', len(C)-1)

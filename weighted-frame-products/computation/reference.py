#!/usr/bin/env python3
"""Integer reference implementation and tests. Needs only Python 3.10+.

With arguments, verify those dimensions using arbitrary-precision integers.
Without arguments, run the regression suite. Intended for small/medium inputs.
"""
from csv import reader
from math import isqrt
from pathlib import Path
import sys

DATA = Path(__file__).resolve().parent / 'data'
D, Q, S = 1 << 22, 1 << 36, 1 << 16


def check(ok, message='check failed'):
    if not ok:
        raise ValueError(message)


def trunc(x, y):
    return -(abs(x)//y) if x < 0 else x//y


def nearest(x, y):
    return trunc(x + (-1 if x < 0 else 1)*(y//2), y)


def inputs(d):
    """One encoded phase vector and its expected checked integer diagnostics."""
    for anchor in DATA.glob('*.txt'):
        csv = anchor.with_suffix('.csv')
        with csv.open() as f:
            rows = reader(f)
            if next(rows)[1] != 'residual_units_2m36':
                continue
            for i, row in enumerate(rows):
                if int(row[0]) == d:
                    with csv.with_suffix('.txt').open() as g:
                        for _ in range(i):
                            next(g)
                        line = next(g)
                    dimension, *r = map(int, line.split())
                    check(dimension == d)
                    return r, tuple(map(int, row[1:]))
    raise ValueError(f'No anchor for {d}')


def decode(r):
    p, neg = divmod(r, 2)
    sign = (-1)**neg
    check(abs(p) <= D)
    return sign*(D*D-p*p), sign*2*p*D, D*D+p*p


def centres(d, phases):
    n, h = d-1, (d-1)//2
    m = n+h
    check(len(phases) == m and 2 <= d <= 16384 and 4096*n*m <= d*S*S)
    # Each sequence entry stores two grid numerators, a coordinate and its sign.
    a = [(0, 0, 0, 0)]*d
    b = [(Q, 0, 0, 0)]*d
    if d % 2 == 0:
        a[d//2] = (Q, 0, 0, 0)
    for k, r in enumerate(phases):
        u, v, t = decode(r)
        x, y = trunc(Q*u, t), trunc(Q*v, t)
        if k < h:
            a[k+1] = (x, y, k, 1)
            a[-k-1] = (x, -y, k, -1)
        else:
            b[k-h+1] = (x, y, k, 1)
    rows, residual = [], 0
    for s in range(1, d//2+1):
        rx, ry = [0]*m, [0]*m
        fx = fy = 0
        for z in [a, b]:
            for j, (x, y, k, g) in enumerate(z):
                u, v, l, f = z[(j+s) % d]
                real, imag = x*u+y*v, y*u-x*v
                fx += real
                fy += imag
                # Differentiate each factor separately, even for coincident indices.
                rx[k] -= 2*g*imag
                ry[k] += 2*g*real
                rx[l] += 2*f*imag
                ry[l] -= 2*f*real
        residual = max(residual, abs(fx), abs(fy))
        rows.append(rx)
        if 2*s != d:
            rows.append(ry)
    C = [[nearest(x, Q*Q//S) for x in row] for row in rows[::2]+rows[1::2]]
    return C, (residual+Q-1)//Q + 8*d


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def verify(d, phases):
    C, upper = centres(d, phases)
    check(1024*upper <= Q, 'residual')
    # Form the entire shifted Gram matrix and a rounded triangular factor.
    shifted = [[dot(u, v) - (i == j)*(5*d*S*S//16)
                for j, v in enumerate(C)] for i, u in enumerate(C)]
    L = []
    for i, row in enumerate(shifted):
        w = []
        for j in range(i):
            w.append(nearest(row[j]-dot(w, L[j]), L[j][-1]))
        v = row[i]-dot(w, w)
        check(v > 0, 'pivot')
        L.append(w+[isqrt(v)])
    # Recompute the residual independently of the factor algorithm.
    err = max(sum(abs(a-dot(u, v)) for a, v in zip(row, L))
              for row, u in zip(shifted, L))
    check(32*err < d*S*S, 'Gram matrix error')
    return upper, err


def run(d):
    vals, expected = inputs(d)
    result = verify(d, vals)
    check(result == expected, f'mismatch at d={d}')
    print(d, *result)


if __name__ == '__main__':
    if len(sys.argv) > 1:
        for number in sys.argv[1:]:
            run(int(number))
    else:
        for d in [2, 3, *range(5, 21), 64, 77, 166, 209, 221, 245, 256]:
            run(d)
        try:
            verify(8, [0]*10)
        except ValueError as e:
            check(str(e) == 'residual')
        else:
            raise RuntimeError('invalid example accepted')

#!/usr/bin/env python3
"""Integer exterior algebra check of the two triple transfers in chain.tex.

Verify the coefficient signs, ranks, and inclusions for the supporting
coordinates, one additional coordinate, and one transverse direction.
The symbolic extension to all dimensions is in chain.tex and the Lean
geometry. No external packages or generated data are needed.
"""
from itertools import product
from math import gcd


def require(ok, message):
    if not ok:
        raise ValueError(message)


def wedge(frame):
    """Input factors are lists of unit coordinate indices, each with sign +1."""
    out = {}
    for term in product(*frame):
        if len(set(term)) < len(term):
            continue
        swaps = sum(a > b for j, b in enumerate(term) for a in term[:j])
        index = tuple(sorted(term))
        out[index] = out.get(index, 0) + (-1)**swaps
    return {i: c for i, c in out.items() if c}


def axpy(a, u, b, v):
    out = {}
    for i in set(u).union(v):
        c = a*u.get(i, 0)+b*v.get(i, 0)
        if c:
            out[i] = c
    return out


def rank(vectors):
    """Exact fraction-free elimination with primitive columns."""
    basis = {}
    for v in vectors:
        while v:
            i = max(v)
            if i not in basis:
                basis[i] = v
                break
            w = basis[i]
            t = axpy(w[i], v, -v[i], w)
            content = gcd(*t.values())
            v = {j: c//content for j, c in t.items()}
    return len(basis)


def tangent(frames, n):
    return [wedge(frame[:j]+[[i]]+frame[j+1:])
            for frame in frames for j in range(len(frame)) for i in range(n)]


def cofactor(frames):
    return [wedge(frame[:j]+frame[j+1:])
            for frame in frames for j in range(len(frame))]


def variation(A, B):
    """Derivative at the diagonal exterior product, in directions A-B."""
    diag = [a+b for a,b in zip(A, B)]
    out = {}
    for j in range(len(A)):
        a = wedge(diag[:j]+[A[j]]+diag[j+1:])
        b = wedge(diag[:j]+[B[j]]+diag[j+1:])
        out = axpy(1, out, 1, axpy(1, a, -1, b))
    return out


def check(p):
    q = 6
    e = p+q-1
    A, B = [[[j+i] for j in range(4)] for i in (0, 4)]
    D = [a+b for a,b in zip(A, B)]
    shared = [] if p == 4 else [[8]]
    basis = [shared+f for f in (A, B, D)]
    horizontal = tangent(basis, e)
    vertical = cofactor(basis)
    gain = variation(A[1:], B[1:]) if p == 4 else variation(A, B)

    if p == 4:
        def detector(v):
            return v.get((1, 2, 7), 0)-v.get((1, 6, 7), 0)
        require(all(detector(v) == 0 for v in vertical), 'cofactor detector')
        require(detector(gain) == 2, 'gain detector')
    W = 3*p*(q-1)+2
    require(rank(tangent(basis, e-1)) == W-3*p, 'supported tangent sum')
    require(rank(horizontal) == W, 'extended tangent sum')
    require(rank(vertical) == 3*p and rank(vertical+[gain]) == 3*p+1,
            'augmented cofactors')

    # Perturb the first diagonal factor in degree four, and the shared
    # coordinate of the third plane in degree five. The projection contains
    # the original tangent sum. The kernel contains e wedged with the gain.
    shifted = basis[:2]+[[basis[2][0]+[e]]+basis[2][1:]]
    cols = tangent(shifted, e+1)
    projected = [{I: c for I,c in v.items() if e not in I} for v in cols]
    ker = [{I+(e,): c for I,c in v.items()} for v in vertical+[gain]]
    require(rank(projected) == rank(horizontal+projected) == W, 'projection')
    require(rank(cols) == rank(cols+ker) == 3*(p*q+1), 'vertical inclusion')
    print(f'p={p} supported={W-3*p} projected={W} kernel={3*p+1} '
          f'shifted={3*(p*q+1)}', 'OK')


if __name__ == '__main__':
    for p in (4, 5):
        check(p)

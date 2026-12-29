"""Finite base checks for dimension lift with two distinguished slots.

Direct computation over the prime field of order 1009. The script uses
only integer arithmetic. A pivot modulo 1009 certifies a nonzero integer
minor. The complete input consists of (p,q,h) and the grid formula below.
"""
from math import isqrt


MOD = 1009


def rref(rows):
    """Return reduced rows and pivot indices."""
    a = [[x % MOD for x in row] for row in rows]
    i, pivots = 0, []
    for j in range(len(a[0])):
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        inverse = pow(a[i][j], -1, MOD)
        a[i] = [x*inverse % MOD for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                a[k] = [(x-row[j]*y) % MOD for x, y in zip(row, a[i])]
        pivots.append(j)
        i += 1
    return a[:i], pivots


def nullspace(rows):
    reduced, pivots = rref(rows)
    result = []
    for j in range(len(rows[0])):
        if j in pivots:
            continue
        v = [0]*len(rows[0])
        v[j] = 1
        for k, pivot in enumerate(pivots):
            v[pivot] = -reduced[k][j] % MOD
        for row in rows:
            if sum(x*y for x, y in zip(row, v)) % MOD:
                raise ValueError("kernel")
        result.append(v)
    return result


def outer(u, v):
    return [x*y % MOD for x in u for y in v]


def basis(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tangent(u, v):
    return ([outer(x, v) for x in basis(len(u))] +
            [outer(u, y) for y in basis(len(v))])


def check(p, q, h):
    b = p+q-2
    k = b+h
    g = (k+h-1)//h
    r = p*q-k
    E, F = basis(p), basis(q)
    normals = [tangent(E[0], F[0]) + [outer(E[1], F[1])]]
    centres = [outer(E[0], F[0]),
               [x+y for x, y in zip(outer(E[1], F[0]), outer(E[0], F[1]))]]
    # Fill each first vector then its second vector, in order.
    entries = iter(pow(2, t*t*t, MOD) for t in range(1, (r-2)*(p+q)+1))
    for _ in range(r-2):
        u = [next(entries) for _ in range(p)]
        v = [next(entries) for _ in range(q)]
        centres.append(outer(u, v))
        normals.append(tangent(u, v))
    if len(rref(centres)[1]) != r:
        raise ValueError("centre rank")
    spaces = [nullspace(centres+T) for T in normals]
    if any(len(N) != h for N in spaces):
        raise ValueError("wrong normal dimension")
    output = []
    for group in (spaces[1:g+1], spaces[:g]):
        stacked = [row for N in group for row in N]
        pivots = rref(stacked)[1]
        if len(pivots) != k:
            raise ValueError(("group rank", p, q, h, len(pivots)))
        output.append(len(pivots))
    print(p, q, h, r, g, *output)


if __name__ == '__main__':
    if any(MOD % t == 0 for t in range(2, isqrt(MOD)+1)):
        raise ValueError("modulus")
    print("p q h r g ordinary marked")
    for dims in ((4, 4, 1), (4, 5, 1), (4, 4, 2), (4, 4, 3)):
        check(*dims)

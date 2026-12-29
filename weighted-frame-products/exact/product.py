#!/usr/bin/env python3
"""Exact weighted product of two Paley inputs, including non-prime field orders.

An exported matrix is a list of strings. Each character names an entry from
the alphabet, a sum of rational multiples of products of square roots.
No nonstandard Python packages needed.
"""
from fractions import Fraction as Q
from functools import cache
import argparse
import json
from math import isqrt


def require(test, msg):
    if not test:
        raise ValueError(msg)


def pp(n):
    """Return (characteristic, degree), or None."""
    if n < 2:
        return None
    p = next((i for i in range(2, isqrt(n)+1) if n % i == 0), n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return (p, k) if n == 1 else None


def digits(x, p, k):
    return [(x // p**i) % p for i in range(k)]


def reduce_poly(f, g, p):
    """Remainder modulo monic g, with ascending coefficients."""
    a = list(f)
    for i in range(len(a)-1, len(g)-2, -1):
        c = a.pop()
        for j, b in enumerate(g[:-1]):
            a[i+1-len(g)+j] = (a[i+1-len(g)+j] - c*b) % p
    return a


def irreducible(p, k):
    # Trial division suffices for the small extension fields in the tests.
    for e in range(1, p**k):
        f = digits(e, p, k) + [1]
        if all(any(reduce_poly(f, digits(b, p, j)+[1], p))
               for j in range(1, k//2+1) for b in range(p**j)):
            return f
    raise ArithmeticError("no irreducible polynomial")


class Field:
    def __init__(self, n):
        require(pp(n) is not None and n % 2, "expected an odd prime power")
        self.n = n
        self.p, self.k = pp(n)
        self.f = irreducible(self.p, self.k)
        self.v = [digits(x, self.p, self.k) for x in range(n)]
        self.squares = {self.mul(x, x) for x in range(n)}
        require(len(self.squares)*2 == n+1, "wrong number of squares")

    def code(self, a):
        return sum((x % self.p)*self.p**i for i, x in enumerate(a))

    @cache
    def sub(self, x, y):
        if self.k == 1:
            return (x-y) % self.p
        return self.code(u-v for u, v in zip(self.v[x], self.v[y]))

    @cache
    def mul(self, x, y):
        if self.k == 1:
            return x*y % self.p
        a = [0]*(2*self.k-1)
        for i, u in enumerate(self.v[x]):
            for j, v in enumerate(self.v[y]):
                a[i+j] += u*v
        return self.code(reduce_poly(a, self.f, self.p))

    def chi(self, x):
        require(x != 0, "expected a nonzero argument for a sign")
        return 1 if x in self.squares else -1


def phase(x):
    """Exponent of i for a real sign."""
    return 0 if x == 1 else 2


def seed(f):
    # Index n is infinity. X is represented by fourth root exponents.
    n = f.n
    a = f.sub(0, next(x for x in range(n) if x not in f.squares))
    alpha = int(n % 4 == 3)
    delta = 1-alpha
    perm = [n] + [next(y for y in range(n) if f.mul(x, y) == a)
                  for x in range(1, n)] + [0]
    weight = [(delta + phase(f.chi(z))) % 4 for z in [a]+list(range(1, n))+[1]]

    def X(i, j):
        if i == j:
            return None
        det = 1 if i == n else f.sub(0, 1) if j == n else f.sub(i, j)
        return (alpha + phase(f.chi(det))) % 4

    return X, perm, weight


def alphabet(N, q):
    L = N-1
    s = Q(N, q-1)
    a = s*(1-s)/(N-2*s)
    b = s-a
    # Generator masks 1,2,4,8 denote t,y,u,i. v = -L*t*y*u/b.
    roots = [a/L, 1-a/L, b, Q(-1)]
    require(roots[0] >= 0 and roots[1] >= 0 and 0 < b <= 1, "bad scale")
    letters = {".": {}}
    for j, name in enumerate("123456789ABCDEFGHIJK"):
        family, power = divmod(j, 4)
        sign = 1 if family % 2 == 1 else -1
        z = ({0: Q(1)} if family == 0 else
             {1: Q(1), 10: Q(sign)} if family <= 2 else
             {4: Q(1), 15: -sign*L/b})
        for _ in range(power):
            z = {k ^ 8: (-v if k & 8 else v) for k, v in z.items()}
        letters[name] = {str(k): str(v) for k, v in z.items()}
    return [str(z) for z in roots], letters


def generate(m, q):
    require(m >= 2 and q > 2*m and q % 4 == 3, "outside product theorem")
    f, g = Field(2*m-1), Field(q)
    X, perm, weight = seed(f)
    roots, alphabet_table = alphabet(2*m, q)
    names = list(alphabet_table)[1:]

    def entry(i, k, j, l):
        if k == l:
            return "." if i == j else names[X(i, j)]
        sig = g.chi(g.sub(k, l))
        if perm[i] == j:
            return names[(3+(sig < 0))*4 + weight[i]]
        # (i X M)_{ij} has just one contributing inner index.
        power = (1+X(i, perm[j])+weight[perm[j]]) % 4
        return names[(1+(sig < 0))*4 + power]

    indices = [(i, k) for i in range(2*m) for k in range(q)]
    matrix = ["".join(entry(i, k, j, l) for j, l in indices)
              for i, k in indices]
    return dict(m=m, q=q, polynomials=[f.f, g.f], squares=roots,
                alphabet=alphabet_table, rows=matrix)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("q", type=int)
    ap.add_argument("file")
    args = ap.parse_args()
    with open(args.file, "w") as out:
        json.dump(generate(args.m, args.q), out, indent=1)
        out.write("\n")

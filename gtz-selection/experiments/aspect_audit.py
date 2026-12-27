#!/usr/bin/env python3
"""Independent exact checks of transfer parameters. No Lean or solver imports.

The small heights used below test the inequalities conditional on a gap.
They do not assert a GTZ failure. The two large cutoffs are described
by their bases and exponents, without expanding those powers.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import ceil, comb, factorial, isqrt


def dimension(r):
    return sum(range(1, r + 1))


def aspect():
    cases = 0
    for r in range(1, 9):
        D = dimension(r)
        for n in range(2 * r, 97):
            for j in range(8):
                q = 2**j
                m = n // (q + 1)
                rhs = n - Q(n, q + 1) - q * (D + 1)
                if m <= r:
                    assert rhs <= 0
                    continue
                # Generate reachable sizes directly by duplicating on either side.
                pairs = {(r, m - r)}
                for _ in range(j):
                    pairs = {p for a, b in pairs for p in
                             ((2*a + b, b), (a, a + 2*b))}
                assert pairs == {(r+i*m, (q-i)*m-r) for i in range(q)}
                assert q * (m + 1 - D) >= rhs + q
                for k in range(r, n - r + 1):
                    assert any((a <= k and b <= n-k) or (b <= k and a <= n-k)
                               for a, b in pairs)
                    cases += 1
            if n >= D + 1:
                q = 1 << (isqrt(n // (D + 1)).bit_length() - 1)
                loss = Q(1, q + 1) + Q(q * (D + 1), n)
                assert 4*n*loss**2 <= 25*(D + 1)
        for k in range(2*r + 1, 97):
            a, b = k - 2*r, r
            assert 0 < a <= k and a + b == k-r and a + 2*b == k
    return cases


def sizes(r):
    m = dimension(r)
    b = sum(1 for _ in combinations(range(m), r))
    assert m == comb(r+1, 2) and b == comb(m, r)
    # Positive-part construction. Each substitution lowers degree by two.
    l = m*r + m
    d = 2 * (2*r) + 1
    q = 2*m*r + 2*m + 2*r*r + 1 + b
    A = m + 1 + factorial(r)*(r + 1)**r
    K = 1 + 2*r*q*A*A
    T = 1 + 2*r*(l - 1)
    assert l*(d - 1) + 1 - 2*T == d - 2
    # Unit probes. Each substitution lowers degree by at least one.
    ell = 1 + m + m*r + b*r + b
    qs = 1 + r*r + b + b
    A0 = (m + 2) + r + 2*m*r*r
    Ks = 1 + 2 + 12*qs*A0*A0
    F = 12*ell + 2
    assert ell*(12 - 1) + 2 <= F
    return (l, d, q, K, T), (ell, 12, qs, Ks, F)


def transfers():
    cases = 0
    for r in range(1, 7):
        m = dimension(r)
        for H in list(range(4, 65)) + [2**257 - 1, 2**257, 2**257 + 1]:
            # Use the smallest C allowed by separation.
            C = Q(H, H-1)
            N = 2*m*H
            assert N >= 8 and N > r and C*(N + 1 - m) > N + 2
            delta = 1 - 1/C
            # Exercise rounding at total mass exactly 1-delta, including zeros.
            for raw in ([1]*m, list(range(1, m+1)), [1] + [0]*(m-1)):
                w = [(1-delta)*a/sum(raw) for a in raw]
                p = [ceil(N*(a + delta/(2*m))) for a in w]
                assert min(p) > 0 and sum(p) <= N
                p[-1] += N - sum(p)
                assert all(Q(b, N)*(1-Q(1, N)) >= a for a, b in zip(w, p))
            q = 1
            while q < 2*H:
                q *= 2
            assert 2*H <= q <= 4*H
            B = 2*H*(4*H*(m+1) + 2)
            for n in (B, B+1, 2*B):
                assert C*(n - Q(n, q+1) - q*(m+1)) > n + 2*C
                cases += 1
    return cases


def rounding():
    for n in range(8, 257):
        e = Q(1, 2*n**3)
        old = (n + (1+e)**2*(n+1))*(2*e + e**2)
        new = (n+1)*(5*e + (5*e/2)**2)
        assert max(old, new) <= Q(1, 2*n)
        assert 2*n**16 * Q(-1, 2*n) == -n**15

    cases = 0
    for n, r in ((8, 3), (9, 4)):
        # Full rank. The large diagonal rows pass. Every other selection
        # is singular or replaces the first diagonal row by a short row.
        T = n**4
        Z = [[T*int(i == j) + int(i == r and j == 0) for j in range(r)]
             for i in range(n)]
        for I in permutations(range(n), r):
            holes = [j for j in range(r) if j not in I]
            j = holes[0] if holes else 0
            v = [T*int(k == j) for k in range(r)]
            u = [sum(a*b for a, b in zip(row, v)) for row in Z]
            test = n*sum(u[i]**2 for i in I) - sum(x*x for x in u)
            # For this probe the quadratic form also follows from the
            # j-th diagonal entry of n Z_I^t Z_I - Z^t Z.
            diag = sum((n*int(i in I) - 1)*Z[i][j]**2 for i in range(n))
            assert test == T*T*diag
            assert (2*test <= -n**15) == bool(holes)
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization flags to enable assertions.")
    for rank in range(1, 5):
        print("rank", rank, "(variables, exponent, constraints, growth, steps)",
              *sizes(rank))
    print("covered dimension tuples", aspect())
    print("conditional threshold checks", transfers())
    print("ordered grid checks", rounding())

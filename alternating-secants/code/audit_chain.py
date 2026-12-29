#!/usr/bin/env python3
"""Independent arithmetic audit of chain.tex in exterior degrees four and five.

Uses integers and rational numbers only. Recover monomial coefficients
from values via Newton interpolation. Replay the finite-strip search rule
from TR31.ChainQuick and independently check signed integer weights using
the dimension formulas in the paper, including all stationarity margins.
No generated tables, Lean install or external dependencies required.
"""
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from argparse import ArgumentParser

# N0, T/N, g, v, w0, b0, start of strip
PARAMS = {4: (4096, 20, 96, 2, 3, 2730, 495),
          5: (256, 40, 600, 3, 4, 192, 82)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def checks(p, X):
    N0, rate, g, v, w0, b0, _ = PARAMS[p]
    N = N0 + X
    a, q = p-1, N-p
    d, c = p*q+1, a*(q-1)
    M, m, n = comb(N, p), comb(N-2, p-2), comb(N-2, p-1)
    avg = Fraction(M, d)
    lo, hi = avg-1, avg+1
    A, B = lo*q/N-4*d, hi*p/N+2
    F = factorial(p)
    yield 'sp', F*N*d*(lo*p-(3*p+1)**2*N**2-3*N)
    yield 'sq', F*N*d*(lo*q-4*d*N)
    yield 'sg', F*N*d*(N**(p-1)-hi*g)
    yield 'side_z', F*N*d*(m-a*(B+3*p*c+d)-p**2)
    yield 'side_A', F*N*d*(A-m-2*p**2)
    yield 'side_B', F*N*d*(n-B*(c+1)-c*c)

    # A sufficient lower bound on the stopping reserve at b = v*N/w0.
    # It proves the inequality at every smaller b by monotonicity.
    b = Fraction(v*N, w0)
    yield 'stop', w0**2*((q-1-b)*(rate*N-p)-b*(3*p*b+1))

    b = b0+X
    H, W, V = comb(p+b-1, p-1), comb(p+b, p), comb(p+b-1, p)
    N, d = 2*b, 2*p*b
    s = Fraction((w0*b)**(p-1), g*v**(p-1))
    T = rate*N
    yield 'row_R', F*(b*H-W-2*p*b*b*(T+N))
    yield 'row_A', F*g*v**(p-1)*(p*V-p*(b*s+3*d*(p*b+1)+N*(T+N))-(a*b)**3)


def coefficients(p):
    """A priori degree at most p+2: highest term is q*N*M in the sq bound."""
    d = p+2
    values = [dict(checks(p, x)) for x in range(d+4)]
    for name in values[0]:
        work = [row[name] for row in values]
        result = [Fraction(0) for _ in range(d+1)]
        # x(x-1)...(x-i+1) in ascending order.
        prod = [1]
        for i in range(d+1):
            for j, a in enumerate(prod):
                result[j] += Fraction(a*work[0], factorial(i))
            prod = [a-i*b for a,b in zip([0]+prod, prod+[0])]
            work = [b-a for a,b in zip(work, work[1:])]
        require(not any(work), f'wrong degree for {name}')
        for x, row in enumerate(values):
            require(sum(a*x**j for j,a in enumerate(result)) == row[name], 'interpolation')
        require(all(a >= 0 and a.denominator == 1 for a in result), (name, result))
        while result and not result[-1]:
            result.pop()
        print('p', p, name, [int(x) for x in result])


def cut(p, a, b, A, B, h, H):
    """Reproduce candidate selection from Quick.pick. Only this heuristic
    uses saturation at zero. The checks of the candidates are signed."""
    r = max(0, H-p*(A+3*h)-B)
    y0 = r//(a*(b-1))
    minimum = max(a*a*b, (a*b)**2-p*max(0, A-y0))
    upper = max(0, B-minimum)//2
    safety = max(0, B+y0-9*p*p*(b-1))*a//(2*p)
    target = min(upper, max(0, r//(2*b-1)-1), max(b+2, safety))
    u = (max(0, r-target)+b-2)//(b-1)
    ell = max(0, r-u*(b-1))
    w = (-max(0, u-2*ell)) % a
    return max(0, u+w-2*ell)//a, w, max(0, ell-w)


def replay(p, N, s, stats):
    """Check all inequalities, with a separate computation of each weight."""
    q, a = N-p, p-1
    d, c = p*q+1, a*(q-1)
    M = comb(N, p)
    rho = M-s*d
    B, h = divmod(s*(d-p)-comb(N-1, p), c)
    A = s-B-3*h
    require(A >= 0 and B >= 0 and -d < rho < d and 0 <= h < c, 'initial division')
    require(s*p-3*N <= B*N <= s*p+2*N and A*N >= s*q-4*d*N, 'initial bounds')
    left = A*(d-p)+B*q+h*(3*(d-p)-1)
    right = B*(q*a+1)+A*p+h*(3*p+1)
    require(left == comb(N-1, p) and right == comb(N-1, a)-rho, 'initial split')

    m, n, k = comb(N-2, p-2), comb(N-2, a), (p-2)**2
    Z, r = divmod(m-k, a)
    z, t = Z-B, k+r
    w = A-z-2*t
    require(min(z, w, t) >= 0 and 3*p <= c, 'opposite cut')
    require(Z*a+t == m and t >= (a-1)**2, 'first side at opposite cut')
    nonline = B*(c+1)+w*p+t*(2*a+1)+h*(3*p+1)
    require(nonline+z == n-rho, 'second weight at opposite cut')
    require(B*(c+1)+c*c <= n and nonline+3*p*c <= n, 'second side at opposite cut')
    require(m+min(n, nonline+z) == min(m+n, right), 'opposite combined')
    require(left+min(m+n, right) == min(M, s*d), 'initial combined')

    b = q-1
    while b >= 4:
        u = 3*p*b+2
        W = (p*b+1)*A+(b+1)*B+u*h
        K = comb(p+b, p)-W
        require(K >= 0, 'negative reserve')
        if K+(b+1)*B >= (u-1)**2 and K >= b*(u-1):
            stats['endpoints'] += 1
            stats['longest'] = max(stats['longest'], q-1-b)
            stats['smallest_terminal_b'] = min(stats.get('smallest_terminal_b', b), b)
            return
        H = comb(p+b-1, p-1)
        y, w, t = cut(p, a, b, A, B, h, H)
        x, z = A-y, B-w-2*t
        require(b >= 5 and min(x, y, z, w, t) >= 0, 'cut parameters')
        G = y*(a*b+1)+w*(b+1)+t*(2*b+1)+3*p*h
        require(a*b+1 >= max(3*p, 2*b+1, p), 'maximum width')
        require(G+(a*b)**2 <= H and G+p*x+a*a*b <= H, 'right prefix')
        Kright = H-G-p*x-z
        require(Kright >= 0, 'right overflow')
        next_weight = (p*(b-1)+1)*x + b*(z+y) + (u-3*p)*h
        Kleft = comb(p+b-1, p)-next_weight-t
        require(Kleft >= 0 and Kleft+Kright == K, 'left capacity and conservation')
        stats['cuts'] += 1
        stats['positive_right_slack'] += int(Kright > 0)
        b, A, B = b-1, x, z+y
    raise ValueError('exhausted dimension')


def strip(p):
    stats = Counter()
    for N in range(PARAMS[p][-1], PARAMS[p][0]):
        low, r = divmod(comb(N, p), p*(N-p)+1)
        for s in sorted({low, low+int(r > 0)}):
            try:
                replay(p, N, s, stats)
            except ValueError as e:
                raise ValueError(f'failed at {(p, N, s)}: {e}') from e
    print('p', p, 'finite strip', dict(sorted(stats.items())))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--coefficients-only', action='store_true')
    args = parser.parse_args()
    for degree in PARAMS:
        coefficients(degree)
    if not args.coefficients_only:
        for degree in PARAMS:
            strip(degree)

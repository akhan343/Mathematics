"""Check the identities behind the 19/54 bound, using fractions only.

Each grid has more points in every coordinate than the degree after
clearing denominators. No Lean files or certificate tables are read.
The fourth-moment inequalities are checked in interval_check.py.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod


def equal(lhs, rhs):
    if lhs != rhs:
        raise ArithmeticError((lhs, rhs))


def falling(r, j):
    return prod(r - k for k in range(j))


def contraction():
    # At rank r use binom(h,j)/binom(r,j), with j counting from the top.
    # Summing contractions marks one of r+1-j indices. The common factor
    # at the next rank must be r+1. Cleared degree at most j+1.
    n = 0
    for h in (1, 3):
        for j in range(h + 1):
            def weight(r):
                return Q(falling(h, j), falling(r, j))
            equal(weight(h), 1)
            for r in range(h, h + j + 2):
                equal((r + 1 - j) * weight(r), (r + 1) * weight(r + 1))
                n += 1
    print("Contraction normalization,", n, "interpolation points")


def elementary(a, b, c):
    return (Q(1), a, (a*a - b)/2, (a**3 - 3*a*b + 2*c)/6)


def newton():
    # Appending one reciprocal root to the list of power sums.
    # Degrees in a,b,c,w at most 3,1,1,3.
    n = 0
    for grid in product(range(4), range(2), range(2), range(4)):
        a, b, c, w = map(Q, grid)
        e = elementary(a, b, c)
        f = elementary(a + w, b + w*w, c + w**3)
        equal(f, (Q(1),) + tuple(e[j] + w*e[j-1] for j in (1, 2, 3)))
        n += 1
    print("Newton recursion,", n, "interpolation points")


A = Q(1, 5)


def upper(v, y):
    return -v*(1-y)**2 + A*(2+(1+2*v)*y)


def moments():
    # Coordinates are rank, mean, centered second and weighted second
    # moments, and argument. The multidegree after clearing r(r-1)(r-2)
    # is bounded by (4,3,1,1,3). In particular the term r*D contributes
    # degree four in r after clearing denominators.
    n = 0
    for grid in product(range(8, 13), range(4), range(2), range(2), range(4)):
        r, S, D, K, x = map(Q, grid)
        v = 1-3/r
        den = falling(r, 3)
        p1 = (r-1)*S
        p2 = (r-1)*S*S + den*D
        p3 = 2*S*p2 - S*S*p1 + den*K
        w = r/3
        e = elementary(w+p1, w*w+p2, w**3+p3)
        E = tuple(e[j]*falling(3, j)/falling(r, j) for j in range(4))
        equal(E[1], 1+3*(1-1/r)*S)
        equal(E[2], 2*S+3*(1-2/r)*S*S-3*(r-2)*D)
        L = r+(3*r-7)*S
        equal(E[3], S*S+v*S**3-L*D+2*K)
        f = sum(t*(-x)**j for j, t in enumerate(E))
        equal(f, (1-S*x)**2*(1-(1+v*S)*x)
              - (3*(r-2)-x*L)*D*x*x - 2*K*x**3)
        corrected = sum(t*(-1)**j for j, t in enumerate(E)) + A*E[2]
        equal(corrected, S*upper(v, S) - (3*(1+A)*(r-2)-L)*D - 2*K)
        n += 1
    print("Cubic and quadratic correction,", n, "interpolation points")


def signs():
    # Write r = 8+h or v = 5/8+h. All right sides below have
    # nonnegative coefficients in h. Each degree is at most two.
    equal(Q(7, 8) - Q(12, 13)*Q(18, 19), Q(1, 1976))
    for h in map(Q, range(3)):
        r = 8+h
        # The linear test gives S < 3r/(4(r-1)) <= 6/7.
        equal(6*4*(r-1) - 7*3*r, 3*h)
        # Variance gap at x = 1/(1+vS) decreases in S up to 1.
        equal(8*r-18, 46+8*h)
        equal(r*(3*(r-2)*(2-3/r)-r-(3*r-7)), 34+18*h+2*h*h)
        # At x = 1 use S <= 1/4.
        equal(4*(3*(r-2)-r)-(3*r-7), 23+5*h)
        v = Q(5, 8)+h
        Z = 1/(12*v)
        equal(12*v-4, Q(7, 2)+12*h)
        # The derivative of upper is smallest at the right endpoint.
        equal(2*v*(1-Z)+A*(1+2*v), Q(23, 15)+Q(12, 5)*h)
        equal(-720*v*upper(v, Z), Q(17, 4)+468*h+720*h*h)
    print("Endpoint signs, 7 polynomial identities and interval slack 1/1976")


if __name__ == "__main__":
    contraction()
    newton()
    moments()
    signs()

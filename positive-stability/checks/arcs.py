"""Rational checks for the numerical inequalities in the rank-two arc bounds.

No transcendental function is evaluated. The enclosures follow from
Taylor's theorem on [0,1] and Machin's elementary arctangent identity.
"""
from fractions import Fraction as F
from math import factorial


def check(condition):
    if not condition:
        raise ArithmeticError("Failed strict rational bound")


def atan_bounds(x):
    # Alternating series, through the term of degree 19 for a lower bound.
    y = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(10))
    return y, y+x**21/21


a, b = atan_bounds(F(1, 5))
c, d = atan_bounds(F(1, 239))
lo, hi = F('3.14159'), F('3.14160')
check(lo < 16*a-4*d < 16*b-4*c < hi < F(22, 7))
check((1-hi**2/27)**2 > 16*F('.025'))
print('Small-arc estimate OK')


def taylor(x, start):
    check(0 <= x <= 1)
    center = sum((-1)**k*x**j/factorial(j)
                 for k, j in enumerate(range(start, 10, 2)))
    return center-F(1, factorial(10)), center+F(1, factorial(10))


for s, r, B in [(F('.14'), F('.300'), F('.0045')),
                (F('.19'), F('.414'), F('.0115'))]:
    lower, upper = taylor(2*r, 1)
    check(r + lower/4 > hi*s)
    check(r < lo/4)
    check(0 < taylor(r, 0)[0])
    tan_bound = taylor(r, 1)[1]/taylor(r, 0)[0]
    check(tan_bound**2*upper/(4*lo) < B)
    check(3*B < s)
    print('Maximum bound OK for arc fraction', s)

for x, y, s, B in [('.025', '.07', '.14', '.0045'),
                   ('.07', '.1', '.19', '.0115'),
                   ('.1', '.28', '.32', '.037'),
                   ('.28', '.5', '.44', F('.44') - F(1, 3))]:
    for t in [F(x), F(y)]:
        # f(t) = t + (1 - sqrt(1+12t(1-t)))/6.
        rhs = 1 + 6*(t - (2*t*F(s) - F(B)))
        check(rhs > 0 and rhs**2 <= 1+12*t*(1-t))
        print('Endpoint OK for arc fraction', s, 'at', t)

check(F('.159')**2 < 4*F('.071')*F('.09'))
check(F('.159')*2*hi < 1)
check((F('.169')*2*lo)**2*F('.99') > 1)
check((F('.177')*2*lo)**2*F('.99') > 1)
check(F('.18')**2*4*lo**2*F('.99')**3 > F('.01'))
check(3 < (2*lo/3)**2 and (2*hi/3-F('.45'))**2 < 3)
check((F('.88')*lo-2*hi/3-F('.05'))**2 > F(1, 3))
print('Polynomial and tangent endpoint checks OK')

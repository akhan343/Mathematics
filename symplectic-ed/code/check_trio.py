"""Exact auxiliary calculations for Theorem 12.13.

All variables are commuting indeterminates over Q. This script checks the
polynomial identities and rational witnesses. The generic count, including
the transfer from diagonal data, is proved separately in Lean.
"""
from math import comb
import platform
import resource
import time

import sympy as sp


def check(value, label):
    if not value:
        raise ArithmeticError(label)


def identity(expression, label):
    check(sp.expand(expression) == 0, label)


def identities():
    a, b, u, v, s, t, x, y, z, w = sp.symbols("a b u v s t x y z w")
    m = sp.Matrix([[u, -s, -a, 0], [-s, v, 0, -b],
                   [-a, 0, 1, -t], [0, -b, -t, 1]])
    f = a**2*b**2 - b**2*u - a**2*v - 2*a*b*s*t + (u*v-s**2)*(1-t**2)
    c = u*(1-t**2) - a**2
    d = v*(1-t**2) - b**2
    g = s*(1-t**2) + a*b*t
    h = a*b*s + t*(u*v - s**2)
    identity(m.det(method="berkowitz") - f, "cell determinant")
    identity(f - f.xreplace({a: b, b: a}) - (a**2-b**2)*(u-v), "orientation")
    identity(c*d-g**2-(1-t**2)*f, "two by two determinant")
    for i, gradient in zip((u, v, s, t), (d, c, -2*g, -2*h)):
        identity(sp.diff(f, i) - gradient, f"derivative in {i}")
    r1, r2, r3, r4 = m*sp.Matrix([x, y, z, w])
    identity(c*x-g*y - ((1-t**2)*r1+a*r3+a*t*r4), "first cofactor")
    identity(d*y-g*x - ((1-t**2)*r2+b*t*r3+b*r4), "second cofactor")
    identity((u*v+s**2)*g-u*s*d-v*s*c-a*b*h+s*f, "fourth cofactor")
    identity(a*b*z*w-((u*v+s**2)*x*y-u*s*x**2-v*s*y**2)
             + b*w*r1 + (u*x-s*y)*r2, "fourth row component")
    moments = sp.Matrix([[s*(1-t**2), t], [t*(u*v-s**2), s]])
    identity(moments.det() - (s**2-u*v*t**2), "moment determinant")
    alpha, beta = sp.symbols("alpha beta")
    gamma = alpha*beta*(1-t**2)
    split = f.subs({u: alpha**2, v: beta**2, s: alpha*beta*t})
    identity(split - (a*b+gamma)**2 + (b*alpha+a*beta)**2, "signed factors")
    ell = (u**2-s**2)*(1-t**2)
    identity((u**2+(s*t)**2-ell)**2 - 4*u**2*(s*t)**2
             - (s**2-u**2*t**2)**2, "scalar discriminant")
    identity((x**2-y**2)**2 + 4*(x*y)**2 - (x**2+y**2)**2, "squared lengths")
    m = sp.symbols("m")
    count = 12*sp.binomial(m, 2)+80*sp.binomial(m, 3)+128*sp.binomial(m, 4)
    identity(3*sp.expand_func(count) - 2*m*(m-1)*(8*m**2-20*m+17), "quartic")


def witnesses():
    test = sp.Matrix([[1, a, a*a-1] for a in (0, 1, 2)])
    check(test.det() != 0, "moment witness")
    pairs = [(1, 4), (2, 7), (3, 11)]
    direct = sp.Matrix([[b, a, -1] for a, b in pairs])
    target = sp.Matrix([a*b for a, b in pairs])
    signed = direct.adjugate()*target
    check(direct.det() == 1 and list(signed) == [9, -17, 15], "signed witness")
    x, y, z = signed
    check(x*y != 0 and x*y != z and all(a*b+z != 0 for a, b in pairs),
          "signed nonvanishing")
    scalar = sp.Matrix([[a*a+b*b, 2*a*b, -1] for a, b in pairs])
    det = scalar.det()
    integers = scalar.adjugate()*target.applyfunc(lambda e: e**2)
    check(det == 172 and list(integers) == [11020, -18288, 38284], "scalar witness")
    u, h, ell = integers/det
    check(u*h != 0 and (u**2+h**2-ell)**2 != 4*u**2*h**2, "scalar discriminant")
    check(all(a*(u-b*b)+b*h != 0 for a, b in pairs), "nonzero slope denominators")
    print("Moment, signed and repeated determinants", test.det(), direct.det(), det)
    print("Signed solution", list(signed), "repeated solution", [u, h, ell])
    simple = 8*4*2*8//8
    repeated = 4*4*2//2
    check((simple, repeated) == (64, 16), "frame arithmetic")
    print("Frame upper bounds", simple, repeated)
    for m in range(2, 6):
        n = 12*comb(m, 2)+(simple+repeated)*comb(m, 3)+128*comb(m, 4)
        print("Quartic at", m, "=", n, "weighted contribution", 2**(m-2)*n)


if __name__ == "__main__":
    start = time.monotonic()
    print("Python", platform.python_version(), "SymPy", sp.__version__, platform.system())
    print("Exact polynomial identities and rational witnesses. No sampling or root search.")
    identities()
    witnesses()
    print("Arithmetic checks passed. Generic completeness is checked separately by Lean.")
    print("Seconds", time.monotonic()-start, "maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


"""Small exact checks of the scale and level formulas in Section 15.

The low-dimensional examples concern fixed, dependent data. No count at a
special datum is used as a generic degree. No floating-point root finder.
"""
import platform
import resource
import sys
import time

import sympy as sp


def rank_one():
    s, x, t, h = sp.symbols("s x T h")
    # U = diag(1, 2). When s != 0, stationarity forces both
    # off-diagonal entries to vanish. Write X = diag(x, 1/x).
    stationarity = x**4 - s*x**3 + 2*s*x - 1
    distance = t*x**2 - (x**2 - s*x)**2 - (1 - 2*s*x)**2
    p = sp.Poly(sp.resultant(stationarity, distance, x), t, s)
    assert p.degree(t) == 4 and p.degree(s) == 8
    assert all(i + j // 2 <= 4 and j % 2 == 0 for i, j in p.monoms())
    assert p.eval(s, 1).as_expr() == t**4 - 15*t**3 + 31*t**2 - 45*t + 9
    print("rank 1, D = diag(1, 2)")
    print("P(s,T) =", sp.collect(p.as_expr(), t))
    pencil = sp.Poly(p.as_expr().subs(t, 7 + h*s**2), s)
    leading = sp.factor(pencil.nth(8))
    assert leading == (h - 5)**2 * (h - 1) * (h - 4)
    print("leading coefficient for T=7+h*s^2 =", leading)
    for slope, size in [(0, 8), (1, 6), (3, 8), (4, 6), (5, 6)]:
        q = sp.Poly(pencil.as_expr().subs(h, slope), s, domain=sp.QQ)
        # No roots at s=0. At s=0 the possible distances are 2 and -2.
        assert q.TC() == 2025 and q.degree() == size
        assert q.gcd(q.diff()).is_one
        # A linear relation L(s,x) and a unit leading coefficient in
        # QQ[s]/(q) give a unique x per scale. Verify using polynomial
        # congruences with no numerical extraction of roots.
        f = distance.subs(t, 7 + slope*s**2)
        linear = sp.subresultants(stationarity, f, x)[-2]
        l = sp.Poly(linear, x)
        assert l.degree() == 1
        u = sp.Poly(l.nth(1), s, domain=sp.QQ)
        v = sp.Poly(l.nth(0), s, domain=sp.QQ)
        coord = (-v * u.invert(q)).rem(q)
        assert q.gcd(coord).is_one
        for equation in (stationarity, f):
            image = sp.Poly(equation.subs(x, coord.as_expr()), s, domain=sp.QQ)
            assert image.rem(q).is_zero
        print("h", slope, "distinct scale-matrix pairs", size, "complete for these data")


def pole():
    # Rank 2, extending Mixed.X0 at scale one. Work with s invertible
    # in QQ[s,b]/(b^2-4s^2+225). At zero b has two simple residues.
    s, b = sp.symbols("s b")
    a = sp.Matrix([[-15, b], [b, 15]])
    x = sp.diag(a, a/4)/s
    u = s*sp.diag(sp.Rational(1, 4), sp.Rational(1, 2), 2, 1)
    zero, eye = sp.zeros(2), sp.eye(2)
    j = zero.row_join(eye).col_join((-eye).row_join(zero))
    residual = (u-x).T*x*j

    def verify_zero(expr):
        num, den = sp.fraction(sp.cancel(expr))
        assert sp.Poly(den, s, domain=sp.QQ).is_monomial
        assert sp.rem(num, b**2-4*s**2+225, b) == 0

    for entry in (x.T*j*x-j, residual+residual.T):
        for term in entry:
            verify_zero(term)
    verify_zero(((x-u).T*(x-u)).trace() - 85*s**2/16 - sp.Rational(17, 2))
    assert x[0, 0] == -15/s
    print("rank 2, D = diag(1/4, 1/2, 2, 1), b^2=4s^2-225")
    print("two exhibited branches with X11=-15/s and distance 17/2+85s^2/16")
    print("verified symplectic and stationarity identities, no completeness claim")


if __name__ == "__main__":
    start = time.monotonic()
    print(platform.platform(), sys.version.split()[0], "SymPy", sp.__version__)
    print("exact rational arithmetic, no random choices or approximate roots")
    rank_one()
    pole()
    print("wall time %.3f s" % (time.monotonic() - start))
    units = "bytes" if sys.platform == "darwin" else "KiB"
    print("peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, units)

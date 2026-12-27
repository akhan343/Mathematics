"""Two critical point calculations over Q. See frontier.tex.

This reference implementation is deliberately literal. Matrix sizes make
it unsuitable for evaluating the unknown cases on ordinary hardware.
No decision oracle, random probes, root approximations or degree tables.
Run with Python + SymPy. The certificates for high budgets are separate.
"""
from itertools import product, count
from functools import cache
from math import prod
import sys
import sympy as sy


def signature(signs):
    """Signs of descending coefficients of a real-rooted polynomial."""
    def variations(seq):
        seq = [s for s in seq if s]
        return sum(a != b for a, b in zip(seq, seq[1:]))
    return variations(signs) - variations([s*(-1)**i for i, s in enumerate(signs)])


def initial(p, *small):
    """Leading coefficient for small[0] << small[1] << ... << 1."""
    p = sy.cancel(p)
    for eps in small:
        if p == 0:
            return sy.S.Zero
        def low(q):
            return sy.Poly(q, eps).terms()[-1][1]
        num, den = sy.fraction(p)
        p = sy.cancel(low(num) / low(den))
    return p


def crit(f, x, t):
    """Hermite matrix routine for critical equations of f + t sum x_i^e."""
    x = tuple(x)
    if not x:
        return f, lambda h: [[1, -h]]
    deg = max(0, sy.Poly(f, *x).total_degree())
    e = 2*(deg//2+1)
    d = e-1
    basis = list(product(range(d), repeat=len(x)))
    ind = {a: i for i, a in enumerate(basis)}
    tail = [sy.Poly(-sy.diff(f, v)/(e*t), *x).terms() for v in x]

    def plus(a, b):
        return tuple(i+j for i, j in zip(a, b))

    @cache
    def normal(a):
        if a in ind:
            return {a: sy.S.One}
        i = next(i for i, v in enumerate(a) if v >= d)
        b = list(a)
        b[i] -= d
        out = {}
        for k, c in tail[i]:
            if c:
                for j, v in normal(plus(b, k)).items():
                    out[j] = out.get(j, 0) + c*v
        return {j: sy.expand(v) for j, v in out.items()}

    @cache
    def trace(a):
        return sy.expand(sum(normal(plus(a, b)).get(b, 0) for b in basis))

    def hermite(h):
        terms = sy.Poly(h, *x).terms()
        @cache
        def entry(a):
            return sy.expand(sum(c*trace(plus(a, b)) for b, c in terms))
        mat = sy.Matrix([[entry(plus(a, b)) for b in basis] for a in basis])
        # The only variable denominator in this matrix is a power of t.
        # It is positive, so clearing it preserves the signature.
        hpow = max(0, max(sy.degree(sy.denom(sy.together(v)), t) for v in mat))
        polynomial = mat.applyfunc(lambda v: sy.expand(t**hpow * v))
        # Orthogonal sums can be evaluated independently.
        parts = [polynomial.extract(b,b) for b in polynomial.connected_components()]
        return [block.charpoly().all_coeffs() for block in parts]

    return f + t*sum(v**e for v in x), hermite


def sign_description(f, x, y):
    """For generic y, encode existence of a real x with f(x,y)=0, f >= 0."""
    t, u = sy.Dummy('t'), sy.Dummy('u')
    ft, hermite = crit(f, x, t)
    h = t-u*ft
    factors = {}

    def factor_sign(c):
        p = initial(c, t, u)
        if p == 0:
            return (0, ())
        num, den = sy.fraction(p)
        # num/den and num*den have the same sign away from the poles.
        scalar, fs = sy.factor_list(num*den, *y)
        indices = [factors.setdefault(q, len(factors)) for q, e in fs if e % 2]
        return (int(sy.sign(scalar)), tuple(indices))

    # At u=0 multiplication by h is t times the identity. Its determinant
    # therefore cannot vanish identically. In the ordered positive limit
    # h has no zero on the critical scheme and h^2 has the sign of 1.
    queries = [[factor_sign(c) for c in block]
               for v in (h, sy.S.One) for block in hermite(v)]

    def feasible(signs):
        value = sum(signature([s*prod(signs[i] for i in I) for s, I in q])
                    for q in queries)
        return value > 0

    return list(factors), feasible


def generic_truth(polys, test, y):
    """Test every realizable strict sign vector by a second critical system."""
    bad = [s for s in product((-1, 1), repeat=len(polys)) if not test(s)]
    if not bad:
        return True
    if not polys or len(bad) == 2**len(polys):
        return False
    # Each rational point with all signs strict certifies an entire open
    # sign cell. This inexpensive negative test has no bearing on acceptance.
    for k in (-2, -1, 0, 1, 2):
        signs = tuple(int(sy.sign(p.subs({v: k for v in y}))) for p in polys)
        if all(signs) and not test(signs):
            return False
    b = prod(polys)**2
    t = sy.Dummy('s')
    _, hermite = crit(-b, y, t)
    moments = {}
    for mask in product((0, 1), repeat=len(polys)):
        h = b*prod(q for q, i in zip(polys, mask) if i)
        moments[mask] = sum(signature([int(sy.sign(initial(c, t))) for c in block])
                            for block in hermite(h))
    for s in bad:
        total = sum(v*prod(a for a, i in zip(s, k) if i)
                    for k, v in moments.items())
        if total < 0 or total % 2**len(polys):
            raise ArithmeticError("inconsistent sign table")
        if total:
            return False
    return True


def dense_equations(equations, x, y):
    """True iff the target vectors y having a solution form a dense set."""
    x, y = tuple(x), tuple(y)
    f = sy.expand(sum(q*q for q in equations))
    if f == 0:
        return True
    if not x:
        return False
    polys, test = sign_description(f, x, y)
    return generic_truth(polys, test, y)


def model(m, r):
    """All programs, first product x^2, free coefficients through x^2."""
    if m < 2 or r < 3:
        raise ValueError("use the affine or quadratic initial case")
    names = count()
    unknowns = []
    X = sy.Symbol("X")
    basis = [X, X*X]

    def linear(inputs):
        z = [sy.Symbol("u%d" % next(names)) for _ in inputs]
        unknowns.extend(z)
        return sum(a*v for a, v in zip(z, inputs))

    for i in range(2, m+1):
        basis.append(sy.expand(linear(basis)*linear(basis)))
    p = sy.Poly(basis[-1] + linear(basis[2:-1]), X)
    # Free overall scaling normalizes the target to be monic.
    y = sy.symbols("y3:%d" % r)
    target = list(y) + [1] + [0]*(2**m-r)
    equations = [p.nth(i)-v for i, v in enumerate(target, 3)]
    return equations, unknowns, y


def covered(m, r):
    if m < 0 or r < 0:
        raise ValueError("nonnegative indices required")
    if r > 2**m:
        return False
    if r <= 2 or m <= 1:
        return True
    # Shortcuts proved using two explicit products in the paper.
    if r == 3 or r == 4 or (m >= 3 and r == 8):
        return True
    return dense_equations(*model(m, r))


def degree(m):
    if m < 0:
        raise ValueError("nonnegative budget required")
    top = min(2**m, m*m+1)
    for r in range(top, -1, -1):
        if covered(m, r):
            return r
    raise ArithmeticError("affine base case missing")


def selfcheck():
    x, y = sy.symbols('x y')
    # In the first test y=0 is missing exactly, but is in the closure.
    for eq, expected in [([x*y-1], True), ([x*x-y], False),
                         ([x*x-y*y], True), ([x*x+1], False),
                         ([x-y, x+y], False), ([x**3-y], True)]:
        answer = dense_equations(eq, [x], [y])
        print(eq, answer, flush=True)
        if answer != expected:
            raise ArithmeticError("unexpected density result")
    # x^2+1 has no negative sign cell. Two polynomials can have dependent signs.
    if not generic_truth([y*y+1], lambda s: s[0] > 0, [y]):
        raise ArithmeticError("unrealizable sign")
    if not generic_truth([y, y+1], lambda s: s != (1,-1), [y]):
        raise ArithmeticError("dependent signs")
    # At an unattained infimum a t-dependent escape to infinity must be rejected.
    print("sign cells PASS", flush=True)
    v = sy.Symbol('v')
    if '--escape' in sys.argv:
        if dense_equations([x*v-1, x], [x,v], [y]):
            raise ArithmeticError("escape to infinity")
        print("unattained infimum (x*v-1)^2+x^2 rejected", flush=True)
    # Check the exact-degree tail on the universal two-product chart.
    eq, _, _ = model(2, 3)
    if len(eq) != 2 or eq[-1] == 0:
        raise ArithmeticError("missing high coefficient condition")
    print("small budgets", [degree(i) for i in range(4)])
    print("PASS")


if __name__ == "__main__":
    if len(sys.argv) == 1 or '--escape' in sys.argv:
        selfcheck()
    else:
        print(degree(int(sys.argv[1])))

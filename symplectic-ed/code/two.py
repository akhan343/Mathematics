"""Exact bivariate series for the two-plane integral. No interpolation."""
from ast import literal_eval
from pathlib import Path
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from time import perf_counter
import resource
import sympy as sp
from flint import fmpz_mpoly_ctx

a, b, c, d, u, v, z, x = sp.symbols("a b c d u v z x")
ctx = fmpz_mpoly_ctx.get(("X", "Y"))
X, Y = ctx.gens()
one = X**0


def cell(A, B):
    return [z + l + r for l, r in product(A, B)]


def pivots(rows):
    radical = [w for w in (z, z+u, z+v, z+u+v)
               if not any(w in row for row in rows)]
    ans = 0
    for i, row in enumerate(rows):
        others = (sp.prod(radical)*sp.prod(w for R in rows[i+1:] for w in R)
                  * sp.prod(1-w for R in rows[:i] for w in R))
        for j in range(len(row)):
            ans += others * sp.prod(1-w for w in row[::-1][:j]) * sp.prod(row[j+1:])
    return ans


def shuffle(A, B):
    if len(A) == 1 or len(B) == 1:
        return pivots([cell(l, r) for l, r in product(A, B)])
    l, h = A
    r, k = B
    p, q = h[0]-l[0], k[0]-r[0]
    f, g, i, j = cell(l, r), cell(h, r), cell(l, k), cell(h, k)
    return sp.cancel((q*pivots([f, g, i, j])-p*pivots([f, i, g, j]))/(q-p))


def chains(w):
    return [[[0]], [[w]], [[0, w]], [[0], [w]], [[w], [0]]]


@cache
def kernel_matrix():
    return [[sp.Poly(shuffle(l, r).subs({u: b-a, v: d-c, z: a+c}), a, b, c, d,
                     domain=sp.ZZ) for r in chains(v)] for l in chains(u)]


def column(a, b, i):
    H, w = a+b, b-a
    J = (2*i-1)/H
    A = -(1-i)*(1-1/H)/(2*a) - J/w
    B = -(1-i)*(1-1/H)/(2*b) + J/w
    C = (1-1/w**2)*J
    den = H if i else 4*a*b*H
    return [sp.cancel(t*den*w**2) for t in (A, B, C, -A/(2*w), B/(2*w))]


def check_table(name, i, j, poly):
    path = Path(__file__).resolve().parents[1] / "lean/SP03/TwoBox.lean"
    src = path.read_text().split("def %s : Table :=" % name)[1].split("\n\n")[0]
    left = list(combinations_with_replacement(range(5-3*i), 2))
    right = list(combinations_with_replacement(range(5-3*j), 2))
    assert literal_eval(src.strip()) == [[poly.get(l+r,0) for r in right] for l in left]


def numerator(i, j):
    vs = a, b, c, d
    def poly(q):
        return sp.Poly(q, *vs, domain=sp.QQ)
    L, R = column(a, b, i), column(c, d, j)
    M = kernel_matrix()
    K = sum(poly(l)*poly(r)*M[p][q] for p, l in enumerate(L) for q, r in enumerate(R))
    K = K.exquo(poly((a-b)**2*(c-d)**2)).set_domain(sp.ZZ)
    assert K.as_expr().xreplace({a:b, b:a}) == K.as_expr()
    assert K.as_expr().xreplace({c:d, d:c}) == K.as_expr()
    check_table(f"K{i}{j}", i, j, K.as_dict())
    degrees = (4-3*i,)*2 + (4-3*j,)*2
    P = {}
    for e, val in K.terms():
        diff = [limit-k for limit, k in zip(degrees, e)]
        assert min(diff) >= 0
        for f in product(*(range(t+1) for t in diff)):
            key = tuple(h+k for h, k in zip(e, f))
            value = int(val)
            for n, k in zip(diff, f):
                value *= comb(n, k)
            P[key] = P.get(key, 0) + value
    check_table(f"P{i}{j}", i, j, P)
    return {k:w for k,w in P.items() if w}


@cache
def residues():
    """Simple, double, and origin terms are derived from the integrand."""
    rho = -2*x/(1+x)
    f = (2*a**2*(a*a-x)*(a*a+2*x*a+x) /
         ((1-x)**2*(1-a)*(a-x)*(1+a)**2*(a+x)**2*(1+2*a+x)*(a*(1+x)+2*x)))
    def at(h, e):
        g = sp.cancel(f*(a-h)**e)
        return sp.factor(g.subs(a, h)), sp.factor(sp.diff(g, a).subs(a, h))
    A, _ = at(x, 1)
    C, B = at(-x, 2)
    D, _ = at(rho, 1)
    e0, e1 = at(0, -2)
    return rho, A, B, -C/x, D, e0, e1


def terms(i, p, q, k, mode):
    """k=0,1 is a singleton. k=2,3 gives intercept and slope in l for k+2l."""
    if i:
        t = sum(w*x**((k+r+s)//2) for w, r, s in
                [(2, p+1, q+1), (1, p+1, q), (1, p, q+1)]
                if k >= abs(r-s) and (k+r+s) % 2 == 0)
        return t/(1-x)**2, 0
    rho, A, B, C, D, e0, e1 = residues()
    n = k+p-q
    t = x**q*(A*x**n + (B+n*C)*(-x)**n)
    w = x**q*D*rho**n
    if k < 2:
        return t+w+x**q*({-3:e0, -4:e1}.get(n, 0)), 0
    assert n >= -2
    if mode:
        return w, 0
    return t, 2*C*x**q*(-x)**n


def univariate(f, axis):
    return ctx.from_dict({(n,0) if axis == 0 else (0,n):int(c)
                          for (n,),c in sp.Poly(f, x, domain=sp.ZZ).terms()})


@cache
def matrix(i, k, mode, axis):
    entries = {}
    den = sp.Poly(1, x, domain=sp.ZZ)
    for p, q in product(range(5-3*i), repeat=2):
        for h, f in enumerate(terms(i, p, q, k, mode)):
            g, r = (sp.Poly(t, x, domain=sp.ZZ) for t in sp.fraction(sp.cancel(f)))
            den = den.lcm(r)
            entries[p, q, h] = g, r
    ans = {key:univariate(g*den.exquo(r), axis) for key,(g,r) in entries.items()}
    t = (X, Y)[axis]
    if k < 2:
        ratio = (one*0, one)
    elif i:
        ratio = (t, one)
    elif mode:
        ratio = (4*t*t, (1+t)**2)
    else:
        ratio = (t*t, one)
    return ans, univariate(den, axis), ratio


def reduce_fraction(n, d):
    g = n.gcd(d)
    return n // g, d // g


def rational(i, j, P):
    numerator, denominator = 0*X, one
    for k in range(4):
        for l, r in product(range(1 if k < 2 else 2-i), range(1 if k < 2 else 2-j)):
            U, den, (g, h) = matrix(i, k, l, 0)
            V, den2, (p, q) = matrix(j, k, r, 1)
            g, h = g*p, h*q
            co = [0*X, 0*X, 0*X]
            for (p, q, s, t), w in P.items():
                for alpha, beta in product(range(2), repeat=2):
                    co[alpha+beta] += U[p,q,alpha]*V[s,t,beta]*w
            n = h*(co[0]*(h-g)**2 + co[1]*g*(h-g) + co[2]*g*(h+g))
            d = den*den2*(h-g)**3
            numerator, denominator = reduce_fraction(numerator*d+n*denominator, denominator*d)
    return reduce_fraction((-1)**(i+j+1)*numerator, 2**(2-i-j)*(1-X*Y)*denominator)


def odd(n, d, axis):
    def negate(f):
        return ctx.from_dict({e:(-1)**e[axis]*val for e,val in f.terms()})
    n, d = reduce_fraction(n*negate(d)-negate(n)*d, 2*(X,Y)[axis]*d*negate(d))
    def halve(f):
        assert all(e[axis] % 2 == 0 for e in f.to_dict())
        return ctx.from_dict({(i//2, j) if axis == 0 else (i, j//2):v
                              for (i,j), v in f.terms()})
    return halve(n), halve(d)


def target(i, j):
    t = a*b
    common = 4*t/((1-a)**2*(1-b)**2)
    if i == 1:
        return -common*(a*t+b*t+12*t+5*a+5*b+8)/(1-t)**2
    if j == 1:
        return common*(3*t*t+t*b*b+16*t*b+22*t+3*a+9*b+10)/((1-t)*(1-t*b))
    return common*(3*t+1)*(a*t+b*t+15*t-2*a-2*b-13)/(1-t)**3


def run(i, j):
    P = numerator(i, j)
    n, d = rational(i, j, P)
    for axis, typ in enumerate([i,j]):
        if typ == 0:
            n, d = odd(n, d, axis)
    def convert(f):
        return sum(int(v)*a**r*b**s for (r,s),v in f.terms())
    H = sp.cancel(convert(n)/convert(d))
    assert sp.cancel(H-target(i,j)) == 0
    print(i,j,len(P),sp.factor(H),flush=True)
    removed = sp.cancel((1-x/b)**2*H.subs(a, x/b))
    assert sp.denom(sp.cancel(b*removed)).subs(b,0) != 0
    diag = sp.factor((removed + b*sp.diff(removed,b)).subs(b,x))
    print("diagonal",diag,flush=True)
    return diag


if __name__ == "__main__":
    start = perf_counter()
    result = sum(run(i,j)*(1 if i==j else 2) for i,j in [(1,1),(0,1),(0,0)])
    assert sp.cancel(result+4*x*(25*x*x+6*x+1)/(1-x)**5) == 0
    print("two-plane diagonal", sp.factor(result))
    print("K and P tables agree with TwoBox.lean")
    print("elapsed seconds %.2f, peak RSS %d (Darwin bytes, Linux KiB)" %
          (perf_counter()-start, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))

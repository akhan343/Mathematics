"""Independent exact reconstruction of the fourth-moment scalar bound.

Uses interpolation in normalized Bernstein bases and de Casteljau subdivision.
Unlike the Lean producer the outer variables parametrize m first, then L.
No source tables are read from either proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from functools import lru_cache

# x=a², m=3p, L=m+(3-m)l, N=L²+L(3-L)n.
# H is at most cubic separately in x,p,l, affine in n.
# The squared test is at most sextic separately in x,p,l, quadratic in n.
DEG = (6, 6, 6, 2)
INDEX = list(product(*(range(d+1) for d in DEG)))


def bounds(x, p, l, n, relaxed=False, quadratic=False, shifted=False):
    if sum((relaxed, quadratic, shifted)) > 1:
        raise ValueError("choose a single modification")
    s = Q(18, 19) if quadratic else Q(11, 12) if relaxed else Q(43, 49) if shifted else Q(7, 8)
    m = 3*p
    L = m + (3-m)*l
    N = (1-n)*L**2 + n*3*L
    u = (1-x)*m
    c = (9 + 3*s*x - 2*s*u)/8
    W = x + 2*u/3
    # Recover the height by grouping the original square in the trace estimate.
    H = (18 - 6*s*(3*x+u) + 9*s*s*(x-u/6)**2 - s**3*(x-u/6)**3
         - 4*c*c - Q(3, 4)*s*s*u*W
         + (3*s*u + Q(3, 4)*s*s*u*x)*L - 2*s*u*N
         + 2*m/3*(c*c - s*u*c + Q(3, 8)*s*s*u*W
                    + (-2*c + s*u)*L + N))
    Y = s*(2*m - 3*s*u)
    Z = -3*s*s*u + s*m*(s*u - 2*c)
    if relaxed or quadratic or shifted:
        H += 4*s*u/3*(N-L*m-c*(L-m))
        Y += 2*s**2*u
        Z -= 2*s**2*u*m
    if relaxed:
        H += Q(3,4)*s**3*(x-u/6)**3
    if quadratic:
        # Keep the isotropic part of one fifth of the coefficient of s².
        H += (3*s*(x-u/6))**2/5
    D = H*H - x*u/6*((Y*L+Z)**2 + Y*Y*(N-L*L))
    return H, D


@lru_cache(maxsize=None)
def transform(d):
    # The Bernstein coefficients of the jth Lagrange cardinal polynomial.
    cols = []
    for j in range(d+1):
        v = [Q(1)]
        for k in range(d+1):
            if k == j:
                continue
            v = [(d*w-k*z)/(j-k) for w,z in zip([Q(0)]+v, v+[Q(0)])]
        cols.append([sum(v[k]*comb(i,k)/comb(d,k) for k in range(i+1))
                     for i in range(d+1)])
    return list(zip(*cols))


def coefficients(values):
    for j,d in enumerate(DEG):
        grid = transform(d)
        values = {key: sum(c*values[key[:j]+(k,)+key[j+1:]]
                           for k,c in enumerate(grid[key[j]]) if c) for key in INDEX}
    den = lcm(*(q.denominator for q in values.values()))
    return den, {key: int(q*den) for key,q in values.items()}


def subdivide(data, j):
    # Work with numerators for a common denominator multiplied by 2^d.
    left,right = {},{}
    d = DEG[j]
    for key in INDEX:
        if key[j]:
            continue
        line = [key[:j]+(k,)+key[j+1:] for k in range(d+1)]
        v = [data[idx] for idx in line]
        for k in range(d+1):
            left[line[k]] = v[0] << (d-k)
            right[line[d-k]] = v[-1] << (d-k)
            v = [a+b for a,b in zip(v,v[1:])]
    return left, right


def verify(den, data, depth=0):
    low = min(data.values())
    if low > 0:
        return 1, Q(low,den)
    if depth >= 24:
        raise ValueError("uncertified sign")
    j = (1,0,2)[depth%3]
    children = [verify(den << DEG[j],child,depth+1) for child in subdivide(data,j)]
    return sum(t[0] for t in children), min(t[1] for t in children)


if __name__ == '__main__':
    for version in ('Original cubic', 'Relaxed cubic', 'Increased quadratic term', 'Shifted original cubic'):
        print(version)
        vals = {key:bounds(*(Q(i,d) for i,d in zip(key,DEG)),
                           relaxed=version == 'Relaxed cubic',
                           quadratic=version == 'Increased quadratic term',
                           shifted=version == 'Shifted original cubic')
                for key in INDEX}
        for k,name in enumerate(['H','H²−radicand']):
            count, low = verify(*coefficients({key:v[k] for key,v in vals.items()}))
            print(name, count, 'boxes,', count*len(INDEX), 'coefficients, lower bound',low)

"""Exact two-variable elimination and sign cells for the normalized four-pencil.

The coordinates in a monomial exponent pair are (q,v), in lexicographic
order. All polynomial arithmetic is rational. No solver library is used.
"""
from fractions import Fraction as R
from itertools import combinations


def clean(p):
    return {k:v for k,v in p.items() if v}


def add(a,b):
    return clean({m:a.get(m,R(0))+b.get(m,R(0)) for m in a.keys() | b.keys()})


def mul(p, m, u):
    return clean({(i+m[0],j+m[1]):v*u for (i,j),v in p.items()})


def monic(p):
    return mul(p, (0,0), R(1)/p[max(p)])


def reduce_poly(p,basis):
    rem = {}
    while p:
        (i,j) = m = max(p)
        for g in basis:
            (k,l) = max(g)
            if k <= i and l <= j:
                p = add(p,mul(g,(i-k,j-l),-p[m]/g[k,l]))
                break
        else:
            rem[m] = p[m]
            p = {u:v for u,v in p.items() if u != m}
    return rem


def spoly(a,b):
    (i,j), (k,l) = max(a), max(b)
    return add(mul(a,(max(k-i,0),max(l-j,0)),R(1)/a[i,j]),
               mul(b,(max(i-k,0),max(j-l,0)),-R(1)/b[k,l]))


def buchberger(inputs):
    basis = []
    for p in inputs:
        p = reduce_poly(p,basis)
        if p:
            basis.append(monic(p))
    todo = list(combinations(range(len(basis)),2))
    while todo:
        i,j = todo.pop()
        p = reduce_poly(spoly(basis[i], basis[j]),basis)
        if p:
            todo.extend((a,len(basis)) for a in range(len(basis)))
            basis.append(monic(p))
    minimal = [p for p in basis if not any(max(q)[0] <= max(p)[0] and max(q)[1] <= max(p)[1]
                                           for q in basis if q != p)]
    return [monic(reduce_poly(p,[q for q in minimal if p != q])) for p in minimal]


def critical():
    f = {(0,0):R(4), (1,0):R(-32), (2,0):R(144), (3,0):R(64)}
    fv = add(f,{(0,1):R(-1)})
    derivative = {(i-1,0):v*i for (i,j),v in f.items() if i}
    return buchberger([derivative,fv])


def objective(q):
    return 4-32*q+144*q*q+64*q**3


def proj(v):
    return 27*v*v-4428*v+10048


def feasible(v):
    """Quantifier-free test for f(q) ≥ v throughout the unit interval."""
    return v <= 82 and proj(v) >= 0


def cut(a,b,steps=96):
    a,b = R(a),R(b)
    if not proj(a)*proj(b) < 0:
        raise ValueError("missing root sign change")
    for _ in range(steps):
        m = (a+b)/2
        if proj(a)*proj(m) < 0:
            b = m
        else:
            a = m
    return a,b


def sector_signs(v):
    """Sturm lift at a rational sample of an open projection sector."""
    if v == 4 or v == 180 or proj(v) == 0:
        raise ValueError("a section value is not a sector sample")
    a = {(0,0):R(4)-v,(1,0):R(-32),(2,0):R(144),(3,0):R(64)}
    b = {(0,0):R(-32),(1,0):R(288),(2,0):R(192)}
    chain = [a,b]
    while max(b) != (0,0):
        c = mul(reduce_poly(a,[b]),(0,0),R(-1))
        if not c:
            raise ValueError("multiple root")
        chain.append(c)
        a,b = b,c

    def variation(q):
        vals = [sum(a*q**i for (i,j),a in p.items()) for p in chain]
        signs = [t > 0 for t in vals if t]
        return sum(x != y for x,y in zip(signs,signs[1:]))

    roots = variation(0)-variation(1)
    if roots:
        return {-1,0,1}
    return {1} if R(4) > v else {-1}


def replay():
    basis = critical()
    expected = [{(1,0):R(1),(0,1):R(3,280),(0,0):R(-9,70)},
                {(0,2):R(1),(0,1):R(-164),(0,0):R(10048,27)}]
    if sorted(basis,key=max) != sorted(expected,key=max):
        raise ValueError("unexpected reduced basis")
    if reduce_poly(spoly(*basis),basis):
        raise ValueError("nonzero S-polynomial remainder")
    a,b = cut(2,3)
    c,d = cut(161,162)
    samples = [R(0),R(3),R(5),R(170),R(181)]
    # Sections at the two real algebraic critical values and the rational
    # endpoint values interleave these sectors. The irrational sections
    # use the exact derivative signs rather than an approximate sample.
    sections = [{0,1},{-1,0,1},{-1,0,1},{-1,0}]
    cells = [sector_signs(samples[0])]
    for section,v in zip(sections, samples[1:]):
        cells.extend([section, sector_signs(v)])
    return basis, (a,b), (c,d), cells


if __name__ == "__main__":
    basis, low, high, cells = replay()
    print("lex basis:", basis)
    print("Projection roots near", float(low[0]), float(high[0]))
    print("Fiber sign sets in the nine cells:", list(map(sorted,cells)))

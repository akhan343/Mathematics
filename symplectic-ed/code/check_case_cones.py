"""Check the direct quadric cone rule by exact simplex determinants.

This is independent of case_flow.py and of all chart generators. For each
support it triangulates the original cone, before collapsing any private
coordinates. Only the displayed small examples are tested here.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from time import perf_counter
import platform
import resource

import flint
from flint import fmpz_mat, fmpq_mat


def simplex_sum(d, monomials):
    """Coordinate rays (0,e_i) and path rays (1,m), demand weight 1."""
    n, p = len(d), len(monomials)
    if not p:
        return Q(0), 0, 0
    assert all(1 + sum(a*b for a,b in zip(d,m)) == -1 for m in monomials)
    # Lift by separated integer costs. Check strictness of all nonbasic
    # inequalities at every feasible vertex instead of assuming genericity.
    cost = [10**(6*i) for i in range(p)]
    value = Q(0)
    count = largest = 0
    for k in range(1,p+1):
        for paths in combinations(range(p),k):
            c = fmpq_mat([[cost[i]] for i in paths])
            others = set(range(p)).difference(paths)
            for missing in combinations(range(n),k-1):
                rows = [[1]+[monomials[i][l] for l in missing] for i in paths]
                det = abs(int(fmpz_mat(rows).det()))
                if not det:
                    continue
                h = fmpq_mat(rows).solve(c)
                slacks = [h[j,0] for j in range(1,k)]
                if any(s<0 for s in slacks):
                    continue
                for i in others:
                    slacks.append(h[0,0]-cost[i]+sum(h[j,0]*monomials[i][l]
                                                      for j,l in enumerate(missing,1)))
                if any(s<0 for s in slacks):
                    continue
                assert all(s>0 for s in slacks)
                # Quotient by retained coordinate rays leaves the small
                # determinant above. Each path has specialized weight -1.
                value += Q(det*(-1)**k,prod(d[l] for l in range(n) if l not in missing))
                largest = max(largest,det)
                count += 1
    assert count
    return value, count, largest


def check(left, right, radical=()):
    # A node is (height, tuple of dual weights). Empty tuples are allowed.
    s,u = len(left),len(right)
    a = [3*x for x,_ in left]
    b = [3*y for y,_ in right]
    pair = {}
    orbits = []
    for i,(_,p) in enumerate(left):
        for j,(_,q) in enumerate(right):
            for x,y in product(p,q):
                w=3*(x+y)
                xp,yp=p[-1-p.index(x)],q[-1-q.index(y)]
                assert w+3*(xp+yp)==a[i]+b[j]
                pair[x,y]=(i,j,w)
                if (x,y)<=(xp,yp):
                    orbits.append((i,j,(x,y),(xp,yp)))
    # Entries with at least one radical index are extra independent coordinates.
    for l,w in enumerate(radical):
        pair[None,l]=(None,None,3*w)
    diffs = [x-y for z in (a,b) for x,y in zip(z,[0]+z)]
    assert all(diffs)
    value = Q(0)
    count = largest = 0
    for k in range(len(pair)+1):
        for support in combinations(pair,k):
            d=diffs+[-1-pair[z][2] for z in support]
            rays=[]
            for i,j,p,q in orbits:
                if p in support and q in support:
                    rays.append([int(l<=i) for l in range(s)]+[int(l<=j) for l in range(u)]
                                +[int(z==p)+int(z==q) for z in support])
            v, n, det = simplex_sum(d,rays)
            value += v
            count += n
            largest=max(largest,det)
    order = Q(0)
    for ls in combinations(range(s+u),s):
        rs=tuple(i for i in range(s+u) if i not in ls)[::-1]
        level=[None]*(s+u)
        for i,v in enumerate(ls):
            level[v]=a[i]
        for j,v in enumerate(rs):
            level[v]=-1-b[j]
        gaps=prod(y-x for x,y in zip(level,level[1:]))
        coeff=prod(-1 if i is not None and ls[i]<rs[j] else Q(w,1+w)
                   for i,j,w in pair.values())
        order+=Q(coeff,a[0]*b[0]*gaps)
    assert value==order, (value,order)
    print("nodes",s,u,"supports",2**len(pair),"simplices",count,"max det",largest,
          "value",value)
    return value


if __name__=="__main__":
    start=perf_counter()
    print("Python",platform.python_version(),platform.system(),platform.machine(),
          "python-flint",flint.__version__,"exact determinants and fractions, t=3, no seed")
    L=(2,(1,))
    P=(5,(1,4))
    Q1=(20,(4,16))
    N=(-8,(-4,))
    E=(7,())
    results=[
        check([L],[L]),                         # one square
        check([P],[L]),                         # pair
        check([P],[Q1]),                        # two parallel arcs
        check([L,N],[Q1],(-2,7)),               # radicals
        check([E,L,N],[L,E,N]),                 # empty nodes
        check([L,N],[L,N,(32,(16,))]),          # six private squares
        check([P,(32,(16,))],[Q1,L]),           # mixed squares and pairs
        check([E],[L]),                         # no monomial
    ]
    assert all(results[:-1]) and results[-1]==0
    print("All eight cone and order sums agree. No roots counted.")
    print("elapsed",round(perf_counter()-start,3),"ru_maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

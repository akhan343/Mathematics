"""Integer search for the failure of combined row scaling and diagonal addition.

Run python3 discovery/row.py from the project. Only Python's standard library
is needed. The output gives the search bounds, all exact witnesses in this
small structured box and two checks of the particular example used by Lean.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from time import perf_counter


def square(a):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*a)] for r in a]


def laplace(a, rows, cols):
    if not cols:
        return 1
    return sum((-1)**j * a[rows[0]][k] *
               laplace(a, rows[1:], cols[:j]+cols[j+1:])
               for j,k in enumerate(cols) if a[rows[0]][k])


def minors(a):
    for k in range(1,5):
        for s in combinations(range(4),k):
            v=laplace(a,s,s)
            if v<=0:
                return
            yield s,v


def candidates(a):
    # The reflected characteristic polynomials before the operation
    # and after deleting the final index are p and q, respectively.
    p,q=[1,0,0,0,0],[1,0,0,0]
    for s,v in minors(a):
        p[len(s)]+=v
        if 3 not in s:
            q[len(s)]+=v
    if not p[4]:
        return
    for y in range(1,8):
        # p(iy)=pr+i*y*pi and q(iy)=qr+i*y*qi
        pr,pi=y**4-p[2]*y*y+p[4],p[3]-p[1]*y*y
        qr,qi=q[3]-q[1]*y*y,q[2]-y*y
        d=qr**2+y*y*qi**2
        b=pi*qr-pr*qi
        c=-(pr*qr+y*y*pi*qi)
        if c<=0 or not (0<b<d):
            continue
        if len(list(minors(square(a))))!=15:
            return
        t,u=Fraction(d,d-b),Fraction(c,d-b)
        assert t*pr+u*qr-(1-t)*y*y*qi==0
        assert t*pi+u*qi+(1-t)*qr==0
        yield y,t,u


def leibniz(a,s):
    return sum((-1)**sum(i>j for i,j in combinations(p,2)) *
               prod(a[i][j] for i,j in zip(s,p)) for p in permutations(s))


def verify(a,y,t,u):
    print('Selected',a,'frequency',y,'multiplier',t,'addition',u)
    for m in (a,square(a)):
        vals=dict(minors(m))
        assert len(vals)==15
        for s,v in vals.items():
            assert 0<v==leibniz(m,s)
        print('Minor minima',[min(v for s,v in vals.items() if len(s)==k) for k in range(1,5)])
    m=[r[:] for r in a]
    m[3]=[t*v for v in m[3]]
    m[3][3]+=u
    p=[1]+[sum(leibniz(m,s) for s in combinations(range(4),k)) for k in range(1,5)]
    print('New coefficients',*[str(v) for v in p])
    assert y**4-p[2]*y*y+p[4]==p[3]-p[1]*y*y==0
    assert t>1 and u>0


def search():
    start=perf_counter()
    print('Ranges: b=3..5,c=2..4,d=14..18,e=27..31,f=25..29,g=6..8,offset=-1..1,y=1..7')
    selected=None
    count=hits=0
    for b,c,d,e,f,g,h in product(range(3,6),range(2,5),range(14,19),
                                  range(27,32),range(25,30),range(6,9),range(-1,2)):
        count+=1
        a=[[2,-b,c,3],[d,2,-4,e],[-1,2,2,-2],[f,3,-g,e*f//d+h]]
        for y,t,u in candidates(a):
            print('Hit',a,y,t,u)
            hits+=1
            if a==[[2,-4,3,3],[16,2,-4,29],[-1,2,2,-2],[27,3,-7,49]] and y==2:
                selected=(a,y,t,u)
    assert selected is not None
    verify(*selected)
    print('Tried',count,'hits',hits,'seconds',perf_counter()-start)


if __name__=='__main__':
    search()

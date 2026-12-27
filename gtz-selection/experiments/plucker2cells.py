"""Simplex interpolation of necessary tests at twelve contacts."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,permutations
from math import gcd,lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2proof import check,cyclo,reduced,add,collect,components,fourier,PENTA,HEXA,cosine


def det3(a,b,c):
    x,y,z=a
    p,q,r=b
    i,j,k=c
    return x*(q*k-r*j)+y*(r*i-p*k)+z*(p*j-q*i)


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def sides(vi,ids,subset,d):
    a=vi[subset[0]]
    u=sub(vi[subset[1]],a)
    if d==3:
        v=sub(vi[subset[2]],a)
        return [det3(u,v,sub(vi[i],a)) for i in ids]
    check(d==2,"face dimension")
    s=list(combinations(range(len(a)),2))
    for j,k in s:
        tests=[u[j]*(vi[i][k]-a[k])-u[k]*(vi[i][j]-a[j]) for i in ids]
        if any(tests):return tests
    return [0]*len(ids)


def triangulate(vi,d,ids=None):
    if ids is None: ids=tuple(range(len(vi)))
    if len(ids)<=d+1:return [ids]
    if d==1:
        return [(min(ids,key=vi.__getitem__),max(ids,key=vi.__getitem__))]
    if d==0:return [(ids[0],)]
    faces=set()
    for subset in combinations(ids,d):
        signs=sides(vi,ids,subset,d)
        if any(signs) and (min(signs)>=0 or max(signs)<=0):
            faces.add(tuple(i for i,s in zip(ids,signs) if not s))
    if not faces:
        return triangulate(vi,d-1,ids)
    parts=[triangulate(vi,d-1,f) for f in sorted(faces)]
    def fans(i):
        return [(i,)+t for p in parts if i not in sum(p,()) for t in p]
    return min(map(fans,ids),key=len)


def transform(f,n,vs):
    den=lcm(*(x.denominator for v in vs for x in v))
    V=[tuple(int(x*den) for x in v)+(den,) for v in vs]
    v0=V[0]
    B=[sub(v,v0) for v in V[1:]]
    vals=Counter()
    for e,c in f.items():
        a=tuple(sum(x*y for x,y in zip(e,v)) for v in B+[v0])
        q,r=divmod(a[-1],n*den)
        vals[a[:-1]+(r,)]+=c if q%2==0 else -c
    m=n*den
    scaled=collect(vals,m)
    g=gcd(m,*(gcd(*e) for e in scaled))
    return m//g,{tuple(x//g for x in e):v for e,v in scaled.items()}


def all_orders(n,D):
    d=len(next(iter(D)))-1
    cn=1<<d
    N=cn*n
    v=[(0,)+tuple(q*cn for q in e[:d]) for e in D]
    for p in permutations(range(d+1)):
        prev=0
        lo=0
        deg=[]
        diff=[]
        for j in range(1,d+1):
            ids=p[:j+1]
            diff=[row[p[j]]-row[p[0]] for row in v] if j==1 else [
                y-(x+z)//2 for y,x,z in zip([row[p[j]] for row in v],exp,[row[p[j-1]] for row in v])]
            if j==1:exp=[row[p[0]] for row in v]
            else:exp=[(x+row[p[j-1]])//2 for row,x in zip(v,exp)]
            g=gcd(prev,*diff) or N
            if g>=2*N:g=gcd(g,N)
            m=max(map(abs,diff))+lo
            check(m%g==0,'degree fails')
            deg.append(m//g)
            lo=(m+lo)//2
            prev=g//2
        yield p,deg

from plucker2proof import pi_hi,scale,powers
from math import comb

# Every packed component stores a signed interval midpoint, scaled by unit.
bits=160
unit=1<<bits
space=640
wide=1<<space
half=wide//2
@lru_cache(None)
def offsets(J):
    return half*sum(1<<(space*i) for i in range(J+1))

@lru_cache(None)
def trig(r,n):
    z,k=divmod(r,n)
    lo,hi=cosine(k,n)
    y=lo*unit//scale
    check((hi-lo)*unit<=scale,"cosine accuracy")
    return y if z%2==0 else -y

@lru_cache(None)
def angle_bounds(n):
    l=pi_hi*unit/(2*n)
    return int(l)+1


@lru_cache(10000)
def bez(k,n,J):
    # Bernstein coefficients of exp(i*pi*k*t/(2*n)), approximated by
    # its Taylor polynomial through degree J-1 on the unit interval.
    v=angle_bounds(n)*abs(k)
    t=unit
    rs=[0]*(J+1)
    im=[0]*(J+1)
    for j in range(J):
        a=t if (j//2)%2==0 else -t
        vals=rs if j%2==0 else im
        for h in range(j,J+1):
            vals[h]+=a*comb(h,j)
        t=(t*v)//(unit*(J-j))
    def pack(arr):
        return sum(t<<(space*j) for j,t in enumerate(arr))
    return pack(rs),pack(im),t+1


def integ(e,n):
    k,r=e
    if k<0:k,r=-k,-r
    q,r=divmod(r,n)
    return (k,r),(-1 if q%2 else 1)


def moment_ok(f,n,j):
    terms=Counter()
    for (k,r),c in f.items():
        t=c*k**j
        terms[r]+=t
        terms[-r]+=(-t if j%2 else t)
    return not any(reduced(terms,n))


def half_line(f,n,J):
    # f has keys (frequency, phase) in units of pi/n. Certify [0,1/2].
    C=defaultdict(int);S=defaultdict(int)
    size=0
    rest=0
    K=0
    for (k,r),c in f.items():
        a=abs(k)
        C[a]+=trig(r,n)*c
        S[a]+=trig(2*r+n,2*n)*(c if k>=0 else -c)
        size+=abs(c)
        K=max(K,a)
    if not size:return 0
    P=0
    for k,co in C.items():
        B,D,e=bez(k,n,J)
        P+=co*B+S[k]*D
    # check the true packed values fit. Rounding errors below are
    # bounded conservatively by elementary integer inequalities.
    check(K<=12*n and 1<=n<=32768 and 40<=J<=100,"frequency or degree cap")
    check(size.bit_length()+2*bits+J+34<space-1,"packing overflow")
    shift=offsets(J)
    out=(P+shift).to_bytes((J+1)*space//8,'little')
    width=space//8
    err=(1<<(J+34))*size*unit
    rest=0
    for (k,r),c in f.items():
        rest+=abs(c)*bez(abs(k),n,J)[2]
    start=True
    for h in range(J+1):
        value=int.from_bytes(out[width*h:width*(h+1)],'little')-half
        lower=value-err
        if h==J:lower-=rest*unit
        if lower>=0:
            start=False
        elif start and value>=-err and h!=J and moment_ok(f,n,h):
            pass
        else:return -1
    return 1


def lineproof(f,n):
    if not f:return 0
    rev={(-k,(r+k)%n):(-c if ((r+k)//n)%2 else c) for (k,r),c in f.items()}
    for s in (f,rev):
        for J in (44,68,96):
            if half_line(s,n,J)>=0:break
        else:
            cols=defaultdict(Counter)
            for (k,r),v in f.items():
                cols[k][r]+=v
                cols[-k][-r]+=v
            if all(not any(reduced(p,n)) for p in cols.values()):
                return 0
            return -1
    return 2


def reordered(n,D,p):
    # Use a power of two in the denominator before successive bisections.
    den=1<<(len(p)-1)
    N=n*den
    out={}
    for e,c in D.items():
        t=(0,)+e[:-1]
        z,r=divmod(e[-1]+t[p[0]],n)
        key=tuple((t[i]-t[p[0]])*den for i in p[1:])+(r*den,)
        out[key]=c if z%2==0 else -c
    return N,out


def eliminate(n,D):
    g=gcd(*(abs(e[0]) for e in D)) or n
    if g>=2*n:g=gcd(g,n)
    check(g%2==0,"even unit")
    d=max(abs(e[0]) for e in D)//g
    Q=[defaultdict(int) for _ in range(2*d+1)]
    for e,c in D.items():
        for k,terms in powers(d,e[0]//g):
            t=k*(g//2)
            b,r=divmod(e[-1]+t,n)
            idx=tuple(i-t for i in e[1:-1])+(r,)
            u=c if b%2==0 else -c
            for j,b in terms:
                Q[j][idx]+=u*b
    return [{e:c for e,c in q.items() if c} for q in Q]


def orderkey(i):
    p,g=i
    a=1
    for x in g[:-1]:a*=2*x+1
    return a*(20+min(150,g[-1]))


def interp(D,n):
    if not D:return 0
    dim=len(next(iter(D)))-1
    if dim==1:return lineproof(D,n)
    if dim==0:
        from plucker2proof import endpoints
        try:endpoints(D,n)
        except ArithmeticError:return -1
        return 1
    pieces=eliminate(n,D)
    total=0
    while pieces:
        for j in (0,-1):
            if pieces:
                c=interp(pieces.pop(j),n)
                if c<0:return -1
                total+=c
    return total


def simplex(D,n,vs):
    m,d=transform(D,n,vs)
    if not d:return 0
    if len(vs)==1:return interp(d,m)
    p,g=min(all_orders(m,d),key=orderkey)
    N,a=reordered(m,d,p)
    return interp(a,N)


def cell_parts(vs):
    c=lcm(*(u.denominator for row in vs for u in row))
    vi=[tuple(int(c*t) for t in row) for row in vs]
    for ints in triangulate(vi,len(vs[0])):
        yield [vs[i] for i in ints]


def cell_test(D,n,vs):
    total=0
    for part in cell_parts(vs):
        count=simplex(D,n,part)
        if count<0:return -1
        total+=count
    return total


def disjoint(D,n):
    # For a tetrahedron we may split two disjoint pairs of barycentric
    # coordinates first and use one univariate test on their total masses.
    v=[(0,)+e[:3] for e in D]
    def degree(i,j):
        vals=[abs(row[i]-row[j]) for row in v]
        g=gcd(*vals) or n
        if g>=2*n:g=gcd(g,n)
        return max(vals)//g
    plans=[]
    for i in range(1,4):
        j,k=sorted({1,2,3}-{i})
        d0,d1=degree(0,i),degree(j,k)
        p=(0,i,j,k) if d0<=d1 else (j,k,0,i)
        plans.append(((2*d0+1)*(2*d1+1),p))
    size,p=min(plans)
    N,a=reordered(n,D,p)
    parts=eliminate(N,a)
    total=0
    for f in parts:
        # The residual labels are the merged pair, then the second pair.
        out={}
        for (x,y,r),c in f.items():
            q,t=divmod(r+x,N)
            out[y-x,-x,t]=c if q%2==0 else -c
        val=interp(out,N)
        if val<0:return -1
        total+=val
    return total

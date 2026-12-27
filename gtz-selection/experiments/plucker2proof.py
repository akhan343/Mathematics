"""Exact integer Fourier checks for thirteen contacts."""
from math import lcm,gcd,comb
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2faces import allgroups
from plucker2pentad import PENTA,HEXA


def check(ok,label):
    if not ok:raise ArithmeticError(label)


@lru_cache(None)
def cyclo(n):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        c=cyclo(d)
        q=[0]*(len(f)-len(c)+1)
        for j in range(len(q)-1,-1,-1):
            s=q[j]=f[j+len(c)-1]
            if s:
                for i,v in enumerate(c):f[i+j]-=s*v
        check(not any(f),"cyclotomic division")
        f=q
    return tuple(f)


def reduced(p,n):
    f=cyclo(2*n)
    a=[0]*n
    for k,t in p.items():
        q,r=divmod(k,n)
        a[r]+= t if q%2==0 else -t
    for j in range(n-len(f),-1,-1):
        t=a[j+len(f)-1]
        if t:
            for i,v in enumerate(f):a[i+j]-=t*v
    return tuple(a[:len(f)-1])


def add(*terms):
    out=Counter()
    for c,p in terms:
        for w,m in p.items():out[w]+=c*m
    return {w:m for w,m in out.items() if m}


def mul(A,B,n):
    out=Counter()
    for w,m in A.items():
        for v,t in B.items():
            u=tuple(a+b for a,b in zip(w,v))
            if u[-1]>=n:
                out[u[:-1]+(u[-1]-n,)]-=m*t
            else:out[u]+=m*t
    return {w:m for w,m in out.items() if m}


def collect(p,n):
    out={}
    for u,c in p.items():out.setdefault(u[:-1],{})[u[-1]]=c
    return {v+(i,):c for v,s in out.items() for i,c in enumerate(reduced(s,n)) if c}


def components(A):
    n=2*lcm(*(t.denominator for v in A for t in v))
    G=[]
    for v in A:
        t=[int(x*(n//2)) for x in v]
        t[-1]+=n//2
        z=Counter()
        for s in (1,-1):
            q,r=divmod(s*t[-1],n)
            z[tuple(s*x for x in t[:-1])+(r,)]+=(-1)**(q%2)
        G.append({e:c for e,c in z.items() if c})
    def form(words):
        out=[]
        for c,mon in words:
            p={(0,)*len(A[0]):1}
            for i in mon:p=mul(p,G[i],n)
            out.append((c,p))
        return collect(add(*out),n)

    return n,G,form


def fourier(A):
    n,G,form=components(A)
    X=[]
    for ws in PENTA:
        p=form(ws)
        if not p:return 'pentad',n,{}
        X.append(add((4,p)))
    U=form(HEXA[0])
    s=add(*[(1,t) for t in X])
    a=add(*[(1,mul(x,mul(g,g,n),n)) for x,g in zip(X[1:],G)])
    D=collect(add((16,mul(U,U,n)),(4,mul(X[0],a,n)),(-1,mul(s,s,n))),n)
    return ('gap' if not D else 'polynomial'),n,D


def strips(vs):
    if len(vs[0])==1:
        return [((min(vs)[0],),(max(vs)[0],),[()])]
    check(len(vs[0])==2,"polygon dimension")
    edges=[]
    for (x,y),(a,b) in combinations(vs,2):
        if x==a:continue
        slope=(b-y)/(a-x)
        offset=y-slope*x
        sign=[j-slope*i-offset for i,j in vs]
        if min(sign)>=0 or max(sign)<=0:
            edges.append((min(x,a),max(x,a),(slope,offset),min(sign)>=0))
    xs=sorted(set(v[0] for v in vs))
    check(len(xs)>1,"polygon width")
    out=[]
    for x,y in zip(xs,xs[1:]):
        low,high=set(),set()
        for i,j,w,s in edges:
            if i<=x and y<=j:
                (low if s else high).add(w)
        check(len(low)==len(high)==1,"convex polygon strips")
        out.append((low.pop(),high.pop(),[(x,),(y,)]))
    return out


@lru_cache(None)
def powers(d,a):
    return [(k,[(2*i-k,comb(d+a,i)*comb(d-a,i-k))
                for i in range(max(0,k),min(d+a,d-a+k)+1)])
            for k in range(a-d,a+d+1)]


def interpolate(f,n,lo,hi):
    g=gcd(n,*(e[-2] for e in f))
    d=max(abs(e[-2]) for e in f)//g
    q=n//g
    m=lcm(n,*(2*q*t.denominator for t in lo+hi))
    low=tuple(int(i*(m//(2*q))) for i in lo)
    step=tuple(int((i-j)*(m//(2*q))) for i,j in zip(hi,lo))
    out=[Counter() for _ in range(2*d+1)]
    for e,c in f.items():
        a=e[-2]//g
        orig=tuple((m//n)*x+2*a*l for x,l in zip(e[:-2]+e[-1:],low))
        for k,terms in powers(d,a):
            b,z=divmod(orig[-1]+k*step[-1],m)
            idx=tuple(x+k*y for x,y in zip(orig[:-1],step))+(z,)
            coef=c if b%2==0 else -c
            for j,u in terms:
                out[j][idx]+=coef*u
    return m,[{e:c for e,c in t.items() if c} for t in out]


def atanbounds(x):
    v=sum(Q((-1)**k,(2*k+1)*x**(2*k+1)) for k in range(72))
    return v,v+Q(1,145*x**145)


l,h=atanbounds(5)
p,q=atanbounds(239)
pi_lo,pi_hi=16*l-4*q,16*h-4*p
scale=10**80


@lru_cache(None)
def cosine(k,n):
    x=int(scale*pi_lo*k/n)
    y=int(scale*pi_hi*k/n)+1
    a=b=u=v=scale
    for j in range(1,56):
        d=scale**2*(2*j-1)*(2*j)
        a=a*x*x//d
        b=(b*y*y+d-1)//d
        if j%2:
            u-=b
            v-=a
        else:
            u+=a
            v+=b
    return u,v+b


def endpoints(f,n):
    if not f:return
    a,b=0,0
    for (k,),c in f.items():
        lo,hi=cosine(k,n)
        a+=c*(lo if c>0 else hi)
        b+=c*(hi if c>0 else lo)
    if a>=0:return
    sums=Counter()
    for (k,),c in f.items():
        sums[k]+=c
        sums[-k]+=c
    check(not any(reduced(sums,n)),("unresolved",n,a,b))


def segment(f,n,vs):
    if not f:return 0
    if not vs[0]:
        endpoints(f,n)
        return 1
    total=0
    for l,h,sub in strips(vs):
        for v in sub:
            delta=sum((a-b)*x for a,b,x in zip(h,l,v+(1,)))
            check(0<=delta<2,"angular interval length")
        m,terms=interpolate(f,n,l,h)
        total+=sum(segment(t,m,sub) for t in terms)
    return total


def tetrahedron(f,n,vs):
    check(len(vs)==4,"tetrahedron")
    base=vs[2]
    cols=[tuple(k*(x-y) for x,y in zip(vs[i],base))
          for i,k in [(0,3),(1,1),(3,1)]]
    s=lcm(*(x.denominator for v in cols+[base] for x in v))
    a=Counter()
    for e,w in f.items():
        x,y,z,c=[sum(i*int(s*j) for i,j in zip(e,v)) for v in cols+[base]]
        b,r=divmod(c+s*e[-1],n*s)
        a[x,y,z,r]+=w if b%2==0 else -w
    m,cols=interpolate(a,n*s,(Q(0),Q(0),Q(0)),(Q(-3),Q(-1),Q(1)))
    return sum(segment(t,m,[(Q(0),Q(0)),(Q(0),Q(1)),(Q(1,3),Q(0))]) for t in cols)


def run():
    unused=[]
    def noangle(index,A):
        check(fourier(A)[0]=="pentad","uncovered pair")
        unused.append(index)
    cells=allgroups(noangle)
    check(len(unused)==1,"unused edge count")
    print("One system with an uncovered pair has an identically zero pentad.")
    bytype=Counter()
    total=0
    for vi,ids,A,vs,v in cells:
        mode,n,D=fourier(A)
        bytype[mode]+=len(ids)
        if not D:continue
        if len(vs[0])==3:
            count=tetrahedron(D,n,vs)
        else:
            count=segment(D,n,vs)
        total+=count
        print(f"System {ids[0]:3d}    copies {len(ids):2d}    terminal tests {count:5d}",
              flush=True)
    print("Closed cells",sum(bytype.values()),"representatives",len(cells))
    print("Discharged cells",dict(bytype),"terminal tests",total)


if __name__=='__main__':
    run()

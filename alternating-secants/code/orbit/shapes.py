"""Coordinate subspaces and torus limits for the finite orbit tests."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from collections import Counter
from math import comb

def full(n):return (1<<n)-1
def bits(x):
    while x:
        u=x&-x
        yield u
        x-=u

def dual(n,g):return tuple(sorted(full(n)^i for i in g))

@lru_cache(256)
def star(a,b):
    return tuple((1<<(a-1+i))|full(a-1) for i in range(b+1))
@lru_cache(256)
def pair(a,b):
    # S spaces for P and Q with dim(P intersect Q) = a-2
    w=full(a-2)
    return tuple(sorted({w|i|j for i in (w+1,2*(w+1)) for j in bits(full(a+b)^w) if i!=j}))

def ball(n,i):
    return {i}|{i^j^k for j in bits(i) for k in bits(full(n)^i)}
@lru_cache(256)
def tangent(a,b):return tuple(sorted(ball(a+b,full(a))))

def twins(p,q):
    n=p+q-1
    c=full(p-2)
    x=3<<(p-2);y=x<<2
    X=ball(n,c|x)|ball(n,c|y)
    Y={a^u for a in (c|x,c|y) for u in bits(a)}
    Y.update((c^1)|i|j for i in bits(x) for j in bits(y))
    assert len(X)==2*(p*(q-1)+1)-4 and len(Y)==2*p+4
    return tuple(sorted(X)),dual(n,Y)

def wedge(a,b):
    out=Counter()
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum((j&(u-1)).bit_count() for u in bits(i))
            out[i|j]+=x*y*(-1)**inv
    return {i:x for i,x in out.items() if x}

def prod(vec):
    res={0:1}
    for v in vec:res=wedge(res,v)
    return res

def positions(columns):
    # Column echelon with lowest binary weights first, over Q.
    pivots={}
    for v in columns:
        x=dict(v)
        while x:
            i=min(x)
            if i not in pivots:
                pivots[i]={j:Fraction(c,x[i]) for j,c in x.items()}
                break
            for j,c in pivots[i].items():
                x[j]=x.get(j,0)-c*x[i] if j!=i else x[j]
            del x[i]
            x={j:c for j,c in x.items() if c}
    return tuple(sorted(pivots))

def small():
    A=[{1<<i:1} for i in range(4)]
    B=[{1<<(i+4):1} for i in range(4)]
    D=[dict(a,**{})|b for a,b in zip(A,B)]
    volumes=[prod(U) for U in (A,B,D)]
    cof=[prod(vs) for U in (A,B,D) for vs in combinations(U,3)]
    extra={i:x*(2*(i&15).bit_count()-4) for i,x in volumes[2].items()}
    data=(positions(wedge(f,t) for f in cof for t in A+B),
          positions(cof),positions(wedge(f,t) for f in volumes for t in A+B),
          positions(volumes),positions(volumes+[extra]))
    assert tuple(map(len,data))==(50,12,12,3,4)
    return data

t4,b3,s5,vol,plus=small()

def triple(p,q):
    n=p+q-1
    c=full(p+4)^255
    E=full(n)^full(p+4)
    X={c|i for i in t4}
    X.update(c|j|i for j in bits(E) for i in b3)
    X.update((c^u)|i for u in bits(c) for i in s5)
    X.update((c^u)|j|i for u in bits(c) for j in bits(E) for i in vol)
    Y={c|i for i in b3}
    Y.update((c^u)|i for u in bits(c) for i in (plus if u==256 else vol))
    assert len(X)==3*(p*(q-1)+1)-1 and len(Y)==3*p+1
    return tuple(sorted(X)),dual(n,Y)

def divide(g,l):
    # Delete coordinate l and divide by that exterior factor when present.
    u=1<<l
    return tuple(tuple(sorted((x&(u-1))|(x>>(l+1)<<l)
                              for x in g if bool(x&u)==i)) for i in range(2))

def classify(a,b,g):
    if len(g)==1:return 3
    if len(g)==b+1:
        common=full(a+b)
        for x in g:common&=x
        if common.bit_count()==a-1:return 1
    if len(g)==a+1:
        total=0
        for x in g:total|=x
        if total.bit_count()==a+1:return 2
    return -1

def canonical(a,b,A,B,C,P,H):
    e=Counter()
    counts=[A,B,C,P]
    for g,t in H:
        if not g or not t:continue
        k=classify(a,b,g)
        if k<0:e[g]+=t
        else:counts[k]+=t
    return a,b,*counts,tuple(sorted(e.items()))

def weight(S):
    a,b,A,B,C,P,H=S
    return (a*b+1)*A+(b+1)*B+(a+1)*C+P+sum(len(g)*t for g,t in H)

def sizes(S):
    a,b,A,B,C,P,H=S
    return [(a*b+1,A),(b+1,B),(a+1,C)]+[(len(g),t) for g,t in H if t]

def deficiency(S):
    a,b,A,B,C,P,H=S
    w=D=0
    M=comb(a+b,a)
    gap=0
    for d,t in sorted(sizes(S),reverse=True):
        if t:
            D=max(d,D)
            w+=d*t
            gap=max(gap,w-d+(d-1)*D+1-M)
    return gap

def blocks(S):
    a,b,A,B,C,P,H=S
    return [(g,t) for g,t in ((tangent(a,b),A),(star(a,b),B),
                          (dual(a+b,star(b,a)),C),*H) if t]

def truncate(S):
    a,b,A,B,C,P,H=S
    excess=weight(S)-comb(a+b,a)
    if excess<=0:return S
    T=list(H)
    while excess:
        if T:
            g,t=T.pop()
            if t>1:T.append((g,t-1))
        else:
            A-=1
            g=tangent(a,b)
        if len(g)>excess:T.append((g[excess:],1))
        excess=max(0,excess-len(g))
    return canonical(a,b,A,B,C,P,T)

def initial(p,n,s,delta):
    q=n-p
    d=p*q+1
    t,h=divmod(s*(d-p)-comb(n-1,p)+delta,(p-1)*(q-1))
    r,j=divmod(h,4)
    A=s-t-2*r-3*j
    if min(A,t)<0:raise ValueError('negative free counts')
    G=[[],[]]
    for count,func in ((r,twins),(j,triple)):
        if count:
            for side,g in zip(G,func(p,q)):side.append((g,count))
    return truncate((p,q-1,A,t,0,0,tuple(G[0]))),truncate((q,p-1,t,A,0,0,tuple(G[1])))


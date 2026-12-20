"""Reproducible structural search, exact witness generation and negative tests.
Uses no floating point and no auxiliary numerical packages.
"""
from itertools import product, permutations
from math import factorial, prod, gcd
from random import Random
from pathlib import Path
from collections import Counter
import json
import sys

root=Path(__file__).resolve().parents[1]
cert=root/'certificates'
def q(n): return 1 << (n+1-(n+1).bit_length())
def need(n):
    k=(n+1).bit_length()-1
    return next(i for i in range(n+1) if (n-i).bit_count()==k)
def deficit(n): return n+1-(1<<((n+1).bit_length()-1))
def maxpairs(n): return (n-need(n))//2

def polar(A):
    """Direct ungrouped inclusion-exclusion, with columns selected by a bitmask."""
    n=len(A)
    neg=[sum(1<<i for i,x in enumerate(row) if x==-1) for row in A]
    value=0
    for s in range(1,1<<n):
        count=s.bit_count()
        p=(-1)**(n-count)
        for row in neg:
            p*=count-2*(s&row).bit_count()
            if not p: break
        value+=p
    return value

def path(n):
    assert n>=6 and n%2==0
    t=n//2-2
    uv=list(product((1,-1),repeat=2))
    rows=[[-u*v for u,v in uv]+[1,-1]*t,[1]*n]
    for i in range(t+1):
        for a in (1,-1):
            r=[a*u if i==0 else a*v if i==t else 1 for u,v in uv]
            for j in range(1,t+1):
                r+= [a,-a] if j in (i,i+1) else [1,1]
            rows.append(r)
    return rows

def path_value(A):
    """Exact contraction after checking all entries against the signed path."""
    n=len(A)
    assert A==path(n)
    t=n//2-2
    F=0
    for x in product((1,-1),repeat=4):
        uv=list(product((1,-1),repeat=2))
        F+=prod(x)*sum(x)*prod(sum(w*b[j] for w,b in zip(x,uv)) for j in (0,1))*sum(
            w*u*v for w,(u,v) in zip(x,uv))
    S=sum(u*v*(u-v)**2 for u,v in product((1,-1),repeat=2))
    assert (F,S)==(128,-8)
    return -(-2)**(t+1)*F*S**t//(2**n)

def rects(n,b):
    """Sizes (rows,columns) of disjoint full rectangles of negatives."""
    r=need(n)
    t=maxpairs(n)
    assert 0<=b<=t
    return [(1,1)]*r+[(2,2)]*(t-b)+[(2,1)]*b

def materialize(n,blocks):
    A=[[1]*n for _ in range(n)]
    i=j=0
    for a,b in blocks:
        assert i+a<=n and j+b<=n
        for k in range(i,i+a): A[k][j:j+b]=[-1]*b
        i+=a
        j+=b
    return A

def rook_eval(n,blocks):
    R=[1]
    for a,b in blocks:
        B={(1,1):[1,1],(2,2):[1,4,2],(2,1):[1,2]}[a,b]
        W=[0]*(len(R)+len(B)-1)
        for i,x in enumerate(R):
            for j,y in enumerate(B): W[i+j]+=x*y
        R=W
    return sum(x*(-2)**j*factorial(n-j) for j,x in enumerate(R))

def simultaneous(n):
    r,t=need(n),maxpairs(n)
    if n<=2: return []
    if (n-r)%2: return rects(n,1)
    return [(1,1)]*r+[(2,2)]*(t-1)

def pairs(A):
    return sum(k//2 for k in Counter(tuple(x[0]*v for v in x) for x in A).values())

def gram_parity(A):
    """GF(2) determinant of I + z B^T B via a division-free
    power-series Schur complement, truncated only beyond degree n.
    Python integer bits are the coefficients of GF(2)[z]."""
    n=len(A)
    cols=[sum((x==-1)<<i for i,x in enumerate(c)) for c in zip(*A)]
    g=[[(i==j)+2*((a&b).bit_count()%2) for j,b in enumerate(cols)] for i,a in enumerate(cols)]
    mask=(1<<(n+1))-1
    def mul(a,b):
        r=0
        while b:
            l=b&-b
            r^=a<<(l.bit_length()-1)
            b-=l
        return r&mask
    d=1
    for i in range(n):
        u=g[i][i]
        assert u&1
        d=mul(d,u)
        inv=1
        while True:
            y=mul(u,inv)^1
            if y==0: break
            inv^=y&-y
        for j in range(i+1,n):
            r=mul(g[i][j],inv)
            if r:
                for l in range(j,n): g[j][l]^=mul(r,g[i][l])
    return sum((d>>j)&1 for j in range(n+1) if (n-j).bit_count()==(n+1).bit_length()-1)%2

def read(path):
    rows=[list(map(int,line.split())) for line in path.read_text().splitlines()]
    (n,v),*A=rows
    assert v==q(n) and len(A)==n and all(len(x)==n and set(x)<={1,-1} for x in A)
    return A

def check_candidates():
    for p in sorted([*cert.glob('max*.txt'),*cert.glob('new*.txt'),*cert.glob('lift*.txt'),cert/'seed34.txt']):
        A=read(p)
        n=len(A)
        assert gram_parity(A)==1
        if p.name.startswith('max'): assert pairs(A)==maxpairs(n)
        print(p.name,'pairs',pairs(A),'ceiling',maxpairs(n),'columns',pairs(zip(*A)))
    for n in range(1,36): assert gram_parity(read(cert/'colbrook'/f'min{n}.txt'))==1
    print('All supplied witnesses pass the independent GF(2) filter')

def audit():
    rng=Random(20261220)
    def pm(): return rng.choice((-1,1))
    for n in range(1,13):
        for _ in range(12):
            A=[[pm() for _ in range(n)] for _ in range(n)]
            v=polar(A)
            if n<=7:
                assert v==sum(prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))
            assert v%q(n)==0 and gram_parity(A)==v//q(n)%2
            d=deficit(n)
            if d<=5:
                u=rng.sample(range(n),d)
                w=rng.sample(range(n),d)
                hits=0
                for signs in product((1,-1),repeat=d):
                    for i,j,x in zip(u,w,signs): A[i][j]=x
                    hits+=gram_parity(A)
                assert hits%2==1
            A=[[pm() for _ in range(n)] for _ in range(n)]
            u=[]
            for i in range(n//2):
                A[2*i+1]=A[2*i][:]
                u.extend((1,-1))
            y=[pm() for _ in range(n)]
            if n%2: y=A[-1][:];u.append(1)
            B=[[1]+y]+[[x]+r for x,r in zip(u,A)]
            assert polar(B)==(1+n%2)*polar(A)
            if n>=2:
                v=polar(A)
                A[0]=A[1]=[pm() for _ in range(n)]
                assert (polar(A)-v)%(2*q(n))==0
        for b in range(maxpairs(n)+1):
            L=rects(n,b)
            assert polar(materialize(n,L))==rook_eval(n,L)
        assert polar(materialize(n,simultaneous(n)))==rook_eval(n,simultaneous(n))
    for n in range(6,21,2):
        A=path(n)
        assert polar(A)==path_value(A)==2**n
        B=[r[:] for r in A]
        B[0][0]*=-1
        try: path_value(B)
        except AssertionError: pass
        else: raise AssertionError('missed a damaged path')
    # Wrong generalizations, all tested exactly.
    assert polar([[1]*3 for _ in range(3)])==3*q(3)
    assert need(5)==0 and deficit(5)==2
    assert polar([[1]*5 for _ in range(5)])==15*q(5)
    # At order five, three repeated rows are incompatible with exact equality.
    # At order four, one matching position can have two completions of different sizes.
    assert polar([[1]*4 for _ in range(4)])==24
    assert polar([[-1,1,1,1]]+[[1]*4]*3)==12
    print('PASS direct permutations, inclusion-exclusion, parity, matching, lifts, pair replacement, sparse boards, path and corruption tests')

def survey():
    out=[]
    for n in [*range(1,101),126,127,128,129,254,255,256,257]:
        r=need(n); t=maxpairs(n)
        vals=[rook_eval(n,rects(n,b)) for b in range(t+1)]
        assert all(v%q(n)==0 and (v//q(n))%2==1 for v in vals)
        A=materialize(n,simultaneous(n))
        v=rook_eval(n,simultaneous(n))
        assert gcd(v//q(n),6)==1 and v%q(n)==0
        assert pairs(A)==pairs(zip(*A))==t
        if n<=16: assert gram_parity(A)
        even=path_value(path(n)) if n>=6 and n%2==0 else None
        assert even is None or even==2**n
        i=min(range(t+1),key=lambda i:abs(vals[i]))
        out.append(dict(n=n,q=q(n),need=r,paired=t,choices=t+1,best_b=i,
                        best_signed=vals[i],unit_mod6_signed=v,path=even))
    print('Orders',len(out),'sparse trials',sum(x['choices'] for x in out))
    print('Exact sparse hits',[x['n'] for x in out if abs(x['best_signed'])==x['q']])
    return json.dumps(out,indent=2)+'\n'

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    check_candidates()
    audit()
    s=survey()
    if '--write' in sys.argv: (cert/'survey.json').write_text(s)
    else: assert (cert/'survey.json').read_text()==s

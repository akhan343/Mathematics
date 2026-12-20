"""Independent small-order challenges to the auxiliary statements."""
from itertools import product
from math import gcd,prod
from random import Random
from structures import need,maxpairs,polar,q,deficit,gram_parity

def matrices(n,h):
    for bits in product((1,-1),repeat=n*h):
        yield [list(bits[j*n:j*n+n]) for j in range(h)]

def family_gcd(n,t):
    # Enumerate complete pairs. Stop once a subset has the claimed gcd,
    # since all other members of the family are divisible by q(n).
    r=need(n)
    C=[[-1 if i<r and i==j else 1 for j in range(n)] for i in range(n-2*t)]
    g=0
    for count,Y in enumerate(matrices(n,t),1):
        A=C+[z for y in Y for z in [y,y]]
        p=polar(A)
        assert p%q(n)==0 and (p//q(n))%2
        g=gcd(p,g)
        if g==q(n): return count
        if count>4000: break
    # Mix the entries to avoid very long initial strings of repeated rows.
    rng=Random(100+n)
    for i in range(2000):
        Y=[[rng.choice((1,-1)) for j in range(n)] for h in range(t)]
        p=polar(C+[z for y in Y for z in [y,y]])
        assert p%q(n)==0 and (p//q(n))%2
        g=gcd(p,g)
        if g==q(n):return count+i+1
    raise AssertionError(n)

def block_bound(rng):
    count=0
    for n in [1,2,3,4,5,6,7,8,9,10]:
        d=deficit(n)
        for h in range(6):
            A=[[1 if h==0 else rng.choice((1,-1)) for _ in range(n)] for _ in range(n)]
            good=0
            for X in matrices(d,d):
                for i,r in enumerate(X):A[i][:d]=r
                b=gram_parity(A)
                if n<=6:assert b==polar(A)//q(n)%2
                good+=b
                count+=1
            assert good>=prod(2**d-2**i for i in range(d))
    print('PASS free square blocks, completions examined',count)

def coupled(rng):
    count=0
    for n in range(2,11):
        for _ in range(8):
            p=list(range(n))
            rng.shuffle(p)
            kap=list(range(n))
            for i in range(0,2*(n//2),2):
                a,b=p[i:i+2]
                kap[a],kap[b]=b,a
            def row():return [rng.choice((1,-1)) for _ in range(n)]
            A=[]
            for j in range(n//2):
                v=row()
                A.extend([v,[v[k] for k in kap]])
            if n%2:
                v=row()
                A.append([v[min(i,kap[i])] for i in range(n)])
            y=A[-1] if n%2 else [1]*n
            M=[[1]+y]+[[(-1)**i]+r for i,r in enumerate(A)]
            assert polar(M)==(1+n%2)*polar(A)
            count+=1
    print('PASS nontrivial simultaneous row and column symmetries',count)

def sparse_adversary():
    # Counterexample to a unit completion even with a free maximum matching
    # when the other entries are prescribed.
    A=[[1]*4 for _ in range(4)]
    A[0][0]=-1
    assert deficit(4)==1 and polar(A)==12 and q(4)==4
    A[0][0]=1
    assert polar(A)==24
    # The proposed unconditional doubling step with an arbitrary final row fails.
    A=[[1,1,1],[1,1,1],[1,1,-1]]
    B=[[1,1,1,1]]+[[(-1)**i]+r for i,r in enumerate(A)]
    assert polar(B)!=2*polar(A)
    print('PASS counterexamples to stronger matching and border claims',polar(A),polar(B))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    rng=Random(20261220)
    for n in range(1,11):print('PASS gcd',n,q(n),'samples',family_gcd(n,maxpairs(n)))
    block_bound(rng)
    coupled(rng)
    sparse_adversary()

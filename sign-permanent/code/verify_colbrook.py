"""Reconstruct full permanents from independent Glynn sums, check side data."""
from pathlib import Path
from math import factorial, gcd, prod
from functools import reduce
from itertools import permutations, product
from subprocess import check_output, run
from random import Random
from tempfile import TemporaryDirectory
import sys

root = Path(__file__).resolve().parents[1]
source = root/'certificates'/'colbrook'
P, R = 2**64-1, 2**64-3
assert gcd(P,R)==1 and gcd(P*R,2)==1

def q(n):
    return 1 << (n+1-(n+1).bit_length())

def reconstruct(n,a,b):
    # n! exceeds the two-modulus product for n=35. Recover per/q by CRT.
    divisor = 2**(n-1)*q(n)
    assert P*R*q(n)>2*factorial(n)
    u,v = a*pow(divisor,-1,P)%P, b*pow(divisor,-1,R)%R
    x = u + P*((v-u)*pow(P,-1,R)%R)
    return (x if x<=P*R//2 else x-P*R)*q(n)

def direct(A):
    return sum(prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(len(A))))

def read(n):
    words = list(map(int,(source/f'min{n}.txt').read_text().split()))
    assert words[:2]==[n,q(n)]
    x = words[2:]
    assert len(x)==n*n and set(x)<={1,-1}
    return [x[j:j+n] for j in range(0,len(x),n)]

def tests(exe):
    rng=Random(11036)
    with TemporaryDirectory() as d:
        for k in range(48):
            n=k%8+1 if k<32 else k+1-13
            A=[[rng.choice([-1,1]) for j in range(n)] for i in range(n)]
            if k>=32:  # test both signs and large sums with repeated rows
                A=[A[0]]*n
                if k%2: A[0]=[-x for x in A[0]]
                expected=(-1)**k*factorial(n)*prod(A[-1])
                if n>24: continue
            else: expected=direct(A)
            f=Path(d)/'a'
            f.write_text(f'{n} 0\n'+' '.join(str(z) for r in A for z in r))
            _,_,a,b=map(int,check_output([exe,str(f)]).split())
            assert reconstruct(n,a,b)==expected
        f.write_text('2 2\n1 1 0 1')
        assert run([exe,str(f)]).returncode!=0
    print('PASS signed permutation tests, repeated-row tests, malformed input')

def verify(file):
    lines=file.read_text().splitlines()
    assert len(lines)==35
    for n,line in enumerate(lines,1):
        m,t,a,b=map(int,line.split())
        A=read(n)
        assert m==n and t==q(n)==reconstruct(n,a,b)
        assert reconstruct(n,(a+1)%P,b)!=t
        if n<=9: assert direct(A)==t
        header,scale,*w=(source/f'min{n}_cofactors.txt').read_text().split()
        w=list(map(int,w))
        assert header=='scale' and int(scale)==q(n-1) and len(w)==n
        # Identify which row was searched. The large side data are not proof inputs.
        rows=[i for i,r in enumerate(A) if sum(x*y for x,y in zip(r,w))*int(scale)==t]
        assert rows, n
        if n<=9:
            assert any(all(direct([r[:j]+r[j+1:] for r in A[:i]+A[i+1:]])==int(scale)*w[j]
                           for j in range(n)) for i in rows)
        def types(X):
            return len({tuple(y*x[0] for y in x) for x in X})
        dist=min((min(d,n-d) for u in range(n) for v in range(u)
                  for d in [sum(x!=y for x,y in zip(A[u],A[v]))]),default=0)
        print(f'PASS n={n:2} permanent={t} types={types(A)},{types(zip(*A))} '
              f'row_distance={dist} cofactor_gcd={reduce(gcd,w)}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    if len(sys.argv)>1: tests(sys.argv[1])
    verify(root/'logs'/'colbrook-residues.txt')
    n,t,a,b=map(int,(root/'logs'/'seed34.txt').read_text().split())
    assert n==34 and t==q(n)==reconstruct(n,a,b)
    print('PASS seed34 reconstruction',t)
    n,t,a,b=map(int,(root/'logs'/'path36.txt').read_text().split())
    assert n==36 and t==2*q(n)==reconstruct(n,a,b)
    print('PASS path36 reconstruction',t)

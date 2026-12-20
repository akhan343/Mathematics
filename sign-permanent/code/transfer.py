"""Attach a path with t internal pairs to a seed with all but one column paired.
The zero case uses three single rows and a different formula.
"""
from structures import path,read,cert,q,polar
from itertools import product
from random import Random
from pathlib import Path
import sys

def seed(n):
    A=read(cert/f'max{n}.txt')
    return list(map(list,zip(A[-1],*A[:-1])))

def attach(A,t):
    m=len(A)
    assert m%2 and t>=0
    assert all(len(row)==m and set(row)<={1,-1} and row[1::2]==row[2::2] for row in A)
    if t:
        G,_,*L=path(2*t+4)
    else:
        H=list(product((1,-1),repeat=2))
        G=[u*v for u,v in H]
        L=[[p[i] for p in H] for i in range(2)]
    F=[[r[0]]*(4+2*t)+r[1:] for r in A]
    M=F+[G+[1,-1]*((m-1)//2)]+[r+[1]*(m-1) for r in L]
    assert len(M)==m+3+2*t and all(len(r)==len(M) and set(r)<={1,-1} for r in M)
    return M

def factor(t):
    return 8 if not t else 2**(2*t+4)

def emit(n,t,p):
    A=attach(seed(n),t)
    v=q(n)*factor(t)
    p.write_text(f'{len(A)} {v}\n'+''.join(' '.join(map(str,r))+'\n' for r in A))

def tests():
    rng=Random(2026)
    hits=0
    for m in (1,3,5,7,9,11):
        for t in range((16-m-3)//2+1):
            for _ in range(3):
                A=[[rng.choice((1,-1))]+[v for j in range(m//2)
                    for v in [rng.choice((1,-1))]*2] for i in range(m)]
                assert polar(attach(A,t))==factor(t)*polar(A)
                hits+=1
    print('PASS paired transfer, independent full permanent computations', hits)
    for m in (1,3,7,15,31):
        for t in range(0,1+(258-m-3)//2):
            A=attach(seed(m),t)
            n=len(A)
            v=q(m)*factor(t)
            if n<=18: assert polar(A)==v
            assert v%q(n)==0
            if t: assert v==2**(n+1-((m+1).bit_length()-1))
            else: assert v==q(n) or m==1
        print('PASS constructed all even orders',m+3,'to',n,'from',m)
    assert 2**(36-4)==2*q(36)
    assert 2**(62-4)==2*q(62)
    assert 2**(64-4)==4*q(64)
    # The invariance of the tail is essential.
    for a in product((-1,1),repeat=9):
        A=[list(a[i:i+3]) for i in (0,3,6)]
        if all(row[1]==row[2] for row in A): continue
        C=[r[:] for r in A]
        for row in C: row[2]=row[1]
        B=attach(C,1)
        for row,base in zip(B,A):row[-1]=base[-1]
        if polar(B)!=factor(1)*polar(A):
            print('PASS failure without paired hypothesis',A,polar(A),polar(B))
            break
    else: raise AssertionError('expected a counterexample to the unrestricted transfer')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    if len(sys.argv)==1: tests()
    else: emit(int(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))

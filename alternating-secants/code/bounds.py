"""Bounds proved by the induction formulas, in vector/affine coordinates."""
from math import comb
from fractions import Fraction
import argparse

def counts(p,n):
    if p==3 and n>=10:
        s=(9*n*n-3*n+10)//162
        return s,s+1
    if p==4 and n>=9:
        t,m=divmod(n-9,8)
        m+=9
        d=4*m-15
        a,b=divmod(comb(m,4),d)
        increment=(16*m*m+104*m+259)//64
        common=a+t*increment+comb(t,2)*(4*m+29)+comb(t,3)*32
        return common,common+t+bool(b)
    raise ValueError("cubic n>=10, quartic n>=9")

def six(n):
    t,r=divmod(n-6,6)
    a,b=[(2,2),(2,4),(3,4),(3,5),(5,6),(6,7)][r]
    delta=t*((6*(r+6)+17)//9)+4*comb(t,2)
    return a+delta,b+delta+t

def test():
    for p in [3,4]:
        for n in range(13-p,2000):
            l,u=counts(p,n)
            r=Fraction(comb(n,p),p*(n-p)+1)
            assert l<=r<=u
            if p==3:
                a,b=six(n)
                assert a<=r<=b
                if n%6==0:
                    k=n//6
                    assert (a,b)==(2*k*k-k+1,2*k*k)
                assert counts(p,n+27)[0]-l==3*n+40
                assert u-l==1
            else:
                assert counts(p,n+8)[0]-l==(16*n*n+104*n+259)//64
                assert u-l<=(n-1)//8
    print("arithmetic regression OK through 1999")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pair",type=int,nargs="*")
    ap.add_argument("--test",action="store_true")
    a=ap.parse_args()
    if a.test:test()
    elif len(a.pair)==2:
        p,n=a.pair
        l,u=counts(p,n)
        M,d=comb(n,p),p*(n-p)+1
        print("p N M d floor ceil independent_through fills_from")
        print(p,n,M,d,M//d,-(-M//d),l,u)
        if p==3:print("six-step thresholds",*six(n))
    else:ap.error("provide p n or --test")

"""Reconstruct all three two-row examples using only exact arithmetic.

Run python3 discovery/two_rows.py in the project. Independent determinant
calculations use the permutation expansion in checks/twodelete.py.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from twodelete import A as five, check, det_principal
from generate import four, entries


def quartic():
    print('Opposite directions, order four')
    check(four)
    check(entries(four))
    for r in (100,500,1000,2000,4000,8000,16000):
        w=(F(1,4),1,1,F(r,4))
        m=[[v*x for x in row] for v,row in zip(w,four)]
        _,a,b,c,d=check(m)
        def test(x):
            t=4*x+a
            u=6*x*x+3*a*x+b
            v=4*x**3+3*a*x*x+2*b*x+c
            z=x**4+a*x**3+b*x*x+c*x+d
            return t*u*v-v*v-t*t*z
        print('Last multiplier',w[3],'tests at 0 and 1',test(0),test(1))
        if test(0)<0<test(1):
            assert w[3]==4000
            return
    raise ValueError('No sign change found')


def adjugate(a):
    def minor(i,j):
        rows=[[x for k,x in enumerate(r) if k!=j]
              for l,r in enumerate(a) if l!=i]
        return det_principal(rows,range(4))
    return [[(-1)**(i+j)*minor(j,i) for j in range(5)] for i in range(5)]


def split(a):
    # Separate terms in the determinant by their final two rows.
    parts=[[0]*6 for _ in range(4)]
    for k in range(6):
        for s in combinations(range(5),k):
            parts[(3 in s)+2*(4 in s)][k]+=det_principal(a,s)
    return parts


def quintic():
    print('Same direction, order five')
    check(five)
    check(entries(five))
    m=adjugate(five)
    print('Adjugate',m)
    check(m)
    check(entries(m))
    d=det_principal(five,range(5))
    assert d==10074
    assert all(sum(x*y for x,y in zip(r,c))==d*(i==j)
               for i,r in enumerate(m) for j,c in enumerate(zip(*five)))
    p=split(m)
    # Search reflected positive imaginary arguments near d / 7.77.
    # The resonance range came from the leading unstable cubic.
    for z in range(1280,1330):
        re=[r[1]*z**4-r[3]*z*z+r[5] for r in p]
        im=[z*(r[0]*z**4-r[2]*z*z+r[4]) for r in p]
        a=lambda x:-re[0]-re[1]*x
        b=lambda x:re[2]+re[3]*x
        c=lambda x:im[0]+im[1]*x
        e=lambda x:-im[2]-im[3]*x
        f=lambda x:b(x)*c(x)-e(x)*a(x)
        for x in range(2,501):
            if not (f(x)<0<f(x+1) and all(a(v)>b(v)>0 for v in (x,x+1))):
                continue
            print('Sign change',z,x,x+1)
            if z!=1296:
                continue
            assert x==113
            print('Real and imaginary coefficients in order 1,x,y,xy')
            print('Real',re,'imaginary',im)
            print('Factor',f(x),f(x+1),'a,b endpoints',a(x),b(x),a(x+1),b(x+1))
            # Hence a zero x in (113,114), y=a(x)/b(x)>1.
            q=split(five)
            # xy times the polynomial for inverse scalings at -i*d/z.
            t=F(-d,z)
            real=[r[1]*t**4-r[3]*t*t+r[5] for r in reversed(q)]
            imag=[t*(r[0]*t**4-r[2]*t*t+r[4]) for r in reversed(q)]
            assert [-z**5*v for v in imag]==[d*v for v in re]
            assert [z**5*v for v in real]==[d*v for v in im]
            print('Reciprocal multipliers give reflected root i times',t)
            return
    raise ValueError('No certified pair found')


if __name__=='__main__':
    quartic()
    quintic()

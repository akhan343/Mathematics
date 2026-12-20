"""Exact proof checks for neighborhoods of degree-32 binomials. No dependencies.

A polynomial is (list of numerators, exponent of D in the denominator).
The same arithmetic supports integer jets (a + b*e, e^2=0) for derivatives.
"""
import json
from math import comb
from pathlib import Path

BITS = 160
D = 1 << BITS
ROWS = [3, *range(5,31)]
N = len(ROWS)
CASES = [(k,s) for k in ROWS for s in ([1,-1] if not k%2 else [1])] + [(31,1)]
CERT = Path(__file__).resolve().parents[1]/"certificates"/"axes.json"

def check(test, reason):
    if not test:
        raise ArithmeticError(reason)

class Jet:
    __slots__ = ("a","b")
    def __init__(self,a,b=0):
        self.a,self.b=a,b
    def __add__(self,other):
        if isinstance(other,int):
            return Jet(self.a+other,self.b)
        return Jet(self.a+other.a,self.b+other.b)
    __radd__ = __add__
    def __mul__(self,other):
        if isinstance(other,int):
            return Jet(self.a*other,self.b*other)
        return Jet(self.a*other.a,self.b*other.a+self.a*other.b)
    __rmul__ = __mul__

def prod(P,Q):
    f,i=P
    g,j=Q
    out=[0]*(len(f)+len(g)-1)
    for a,x in enumerate(f):
        for b,y in enumerate(g):
            out[a+b]+=x*y
    return out,i+j

def plus(P,Q):
    f,i=P
    g,j=Q
    k=max(i,j)
    out=[0]*max(len(f),len(g))
    for h,e in ((f,i),(g,j)):
        w=D**(k-e)
        for a,x in enumerate(h):
            out[a]+=x*w
    return out,k

def mono(n): return [0]*n+[1],0

def chart(shape,z):
    # Effective centered monic octic register, obtainable by one product.
    b=[mono(i) for i in [0,1,2,4]]
    h=mono(8)
    for c,i in zip(z,[6,5,3]):
        h=plus(h,prod(([c],1),mono(i)))
    b.append(h)
    weights=iter(z[3:])
    def factor(j):
        q=b[j]
        for a in b[1:j]:
            q=plus(q,prod(([next(weights)],1),a))
        return q
    for l,r in [(3,4),(3+shape,5),(6-shape,6)]:
        b.append(prod(factor(l),factor(r)))
    p=b[7]
    for a in b[4:7]:
        p=plus(p,prod(([next(weights)],1),a))
    check(next(weights,None) is None, "weight count")
    return p

def target(j,s,d):
    if j==31:
        # (x-1/32)^32 + (x-1/32)^31, multiplied by d.
        check(d%32**32==0,"scale")
        return [(-1)**(32-i)*(comb(32,i)-32*comb(31,i))*(d//32**(32-i)) for i in ROWS]
    return [s*d*(i==j) for i in ROWS]

def data(j,s,shape,z):
    v,e=chart(shape,z)
    d=D**e
    check(len(v)==33 and v[32]==d and v[31]==0,"leading coefficients")
    residual=[v[i]-a for i,a in zip(ROWS,target(j,s,d))]
    jac=[[0]*N for _ in ROWS]
    for c in range(N):
        w,k=chart(shape,[Jet(x,D*(i==c)) for i,x in enumerate(z)])
        check(k==e,"derivative scale")
        for r,i in enumerate(ROWS):
            check(w[i].a==v[i],"jet mismatch")
            jac[r][c]=w[i].b
    return residual,jac,d

def preconditioner(jac,d):
    # Floor-rounded fixed-point elimination. Its result is checked afresh.
    a=[[x*D//d for x in row]+[D*(i==j) for j in range(N)] for i,row in enumerate(jac)]
    for k in range(N):
        j=max(range(k,N),key=lambda i:abs(a[i][k]))
        a[k],a[j]=a[j],a[k]
        pivot=a[k][k]
        check(pivot!=0,"zero pivot")
        a[k]=[x*D//pivot for x in a[k]]
        for i in range(N):
            if i!=k:
                t=a[i][k]
                a[i]=[x-t*y//D for x,y in zip(a[i],a[k])]
    return [row[N:] for row in a]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def verify_one(j,s,shape,z):
    check(shape in (0,1,2) and type(shape)==int,"shape")
    check(len(z)==N and all(type(x)==int for x in z),"coordinates")
    b,J,d=data(j,s,shape,z)
    A=preconditioner(J,d)
    den=D*d
    err=max(abs(dot(row,b)) for row in A)
    norm=max(sum(map(abs,row)) for row in A)
    cols=list(zip(*J))
    defect=max(sum(abs((i==k)*den-dot(row,col)) for k,col in enumerate(cols))
               for i,row in enumerate(A))
    # Positive-coefficient majorant at |z|+1 bounds every order of the expansion.
    v,e=chart(shape,[abs(x)+D for x in z])
    check(D**e==d,"majorant scale")
    M=max(v[i] for i in ROWS)
    check(2**120*err<=den,"center displacement")
    check(norm<=D*2**32,"preconditioner norm")
    check(4*defect<=den,"linear defect")
    check(M<=d*2**36,"Taylor majorant")
    # For radius r=2^-80, target radius 2^-120, the Lipschitz bound is
    # 1/4 + 2*r*2^32*2^36 < 1/2. Center shift <= 2^-120*(1+2^32) < r/2.
    check(8*norm*M < den*2**80 and 2*(err*2**120+norm*d)<den*2**40,"box")
    print(f"j={j:2d} s={s:2d} pivot={16+4*shape}   PASS")

def verify():
    records=json.loads(CERT.read_text())
    check([(j,s) for j,s,_,_ in records]==CASES,"incomplete case set")
    for v in records:
        verify_one(*v)
    print(f"{len(records)} exact checks. Source radius 2^-80. Target radius 2^-120.")
    print("All preconditioned defects <= 1/4, displacements <= 2^-120,")
    print("preconditioner norms <= 2^32, Taylor majorants <= 2^36.")

if __name__=='__main__':
    verify()

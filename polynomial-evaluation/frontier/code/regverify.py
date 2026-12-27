"""Reconstruct a monomial regularity certificate for strict degree charts in MF-25.
Only Python integers used in verification. With --refine give the output of seek.py.
Without --refine give a JSON certificate created on the first run.
"""
import sys,json
from pathlib import Path
BITS = 224
D = 1 << BITS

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

def chart(ops,z):
    b=[mono(0),mono(1)]
    weights=iter(z)
    def factor(j):
        check(0<j<len(b),"factor outside budget")
        q=b[j]
        for a in b[1:j]:
            q=plus(q,prod(([next(weights)],1),a))
        return q
    for l,r in ops:
        q=prod(factor(l),factor(r))
        check(len(q[0])>len(b[-1][0]),"degree not increasing")
        b.append(q)
    q=b[-1]
    for a in b[1:-1]:
        q=plus(q,prod(([next(weights)],1),a))
    check(next(weights,None) is None, "weight count")
    return q

def data(ops,z,idx):
    v,e=chart(ops,z)
    d=D**e
    check(len(v)==N+2 and v[N+1]==d and v[0]==0,"leading and trailing")
    jac=[]
    for c in idx:
        w,k=chart(ops,[Jet(x,D*(i==c)) for i,x in enumerate(z)])
        check(k==e,"derivative scale")
        w=[Jet(a) if isinstance(a,int) else a for a in w]
        check([a.a for a in w]==v,"jet mismatch")
        jac.append([a.b for a in w[1:-1]])
    return v[1:-1],list(zip(*jac)),d

def verify(m,n,ops,z,idx):
    global N
    N=n-1
    check(m==len(ops),"budget")
    check(len(idx)==N and len(set(idx))==N and all(type(c)==int and 0<=c<len(z) for c in idx),"indices")
    check(all(type(x)==int for x in z),"coordinates")
    b,J,d=data(ops,z,idx)
    A=preconditioner(J,d)
    den=D*d
    err=max(abs(dot(row,b)) for row in A)
    norm=max(sum(map(abs,row)) for row in A)
    cols=list(zip(*J))
    defect=max(sum(abs((i==k)*den-dot(row,col)) for k,col in enumerate(cols))
               for i,row in enumerate(A))
    v,e=chart(ops,[abs(x)+D for x in z])
    check(D**e==d,"majorant scale")
    M=max(v[1:-1])
    def expupper(num,den):
        return num.bit_length()-den.bit_length()+1
    print("Log2 upper bounds for displacement, norm, defect, majorant:",
          expupper(err,den),expupper(norm,D),expupper(defect,den),expupper(M,d))
    check(2**168*err<=den,"center displacement")
    check(norm<=D*2**40,"preconditioner norm")
    check(4*defect<=den,"linear defect")
    check(M<=d*2**72,"Taylor majorant")
    # For radius r=2^-120, target radius 2^-168, the Lipschitz bound is
    # 1/4 + 2*r*2^40*2^72 < 1/2. Center shift <= 2^-168*(1+2^40) < r/2.
    check(8*norm*M < den*2**120 and 2*(err*2**168+norm*d)<den*2**48,"box")
    print(f"m={m} degree={n} PASS")

def refine(raw):
    global N
    N=raw["ds"][-1]-1
    m=len(raw["ops"])
    idx=sorted(raw["cols"]+[len(raw["z"])+i for i in range(m)])
    z=[round(D*a) for a in raw["z"]+raw["weights"][1:-1]]
    ops=raw["ops"]
    for _ in range(5):
        b,J,d=data(ops,z,idx)
        A=preconditioner(J,d)
        for c,row in zip(idx,A):
            z[c]-=dot(row,b)//d
    return dict(m=m,n=N+1,ops=ops,z=z,idx=idx)

if __name__=="__main__":
    for arg in sys.argv[1:]:
        if arg=="--refine":continue
        cert=json.loads(Path(arg).read_text())
        if "--refine" in sys.argv:
            cert=refine(cert)
            Path("reg-"+arg).write_text(json.dumps(cert,indent=1)+"\n")
        verify(**cert)

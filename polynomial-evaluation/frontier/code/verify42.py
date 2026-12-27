"""Exact proof of regular monic targets for the duplicate 42 chart."""
import regverify as r
from regverify import check,plus,prod,mono,Jet,dot,D,preconditioner
from math import comb
from pathlib import Path
import sys,json

rows=list(range(3,42))
r.N=N=len(rows)
def chart(z,major=False):
    b=[mono(i) for i in [0,1,2,4]]
    b[3]=plus(b[3],prod(([z[0]],1),mono(3)))
    C=mono(6)
    for x,i in zip(z[1:],[5,3]):
        C=plus(C,prod(([x],1),mono(i)))
    b.append(C)
    weights=iter(z[3:])
    def fac(k):
        v=b[k]
        for h in b[1:k]:
            v=plus(v,prod(([next(weights)],1),h))
        return v
    def low():
        v=([0],0)
        for h in b[1:5]:
            v=plus(v,prod(([next(weights)],1),h))
        return v
    b.append(prod(fac(4),fac(4)))
    M,U,A,B,T=fac(5),fac(4),low(),low(),([next(weights)],1)
    sn=([1 if major else -1],0)
    H=plus(prod(M,U),prod(A,B))
    E=plus(plus(prod(M,M),prod(sn,prod(A,A))),prod(T,plus(prod(U,U),prod(sn,prod(B,B)))))
    b.extend([H,E])
    q=prod(fac(6),fac(7))
    for a in b[4:]:
        q=plus(q,prod(([next(weights)],1),a))
    q=plus(q,prod(([next(weights)],1),b[3]))
    check(next(weights,None) is None,"number of parameters")
    return q


def data(z,cols):
    v,e=chart(z)
    d=D**e
    check(len(v)==43 and v[42]==d,"monic")
    jac=[]
    for c in cols:
        w,h=chart([Jet(x,D*(i==c)) for i,x in enumerate(z)])
        check(h==e,"derivative scale")
        check(all(w[i].a==v[i] for i in rows),"jet mismatch")
        jac.append([w[i].b for i in rows])
    return [v[i] for i in rows],list(zip(*jac)),d

def verify(z,cols):
    check(len(z)==41 and all(type(x)==int for x in z),"coordinates")
    check(len(cols)==N and len(set(cols))==N and all(type(i)==int and 0<=i<41 for i in cols),"columns")
    check(z[24]*2**100>D,"T strictly positive")
    b,J,d=data(z,cols)
    A=preconditioner(J,d)
    den=D*d
    err=max(abs(dot(row,b)) for row in A)
    norm=max(sum(map(abs,row)) for row in A)
    cols=list(zip(*J))
    defect=max(sum(abs((i==j)*den-dot(row,col)) for j,col in enumerate(cols))
               for i,row in enumerate(A))
    v,e=chart([abs(x)+D for x in z],True)
    check(D**e==d,"majorant scale")
    M=max(v[i] for i in rows)
    vals=[num.bit_length()-denom.bit_length()+1 for num,denom in [(err,den),(norm,D),(defect,den),(M,d)]]
    print("degree 42 log2 bounds",*vals,flush=True)
    check(2**168*err<=den,"center displacement")
    check(norm<=D*2**40,"preconditioner norm")
    check(4*defect<=den,"linear defect")
    check(M<=d*2**72,"Taylor majorant")
    check(8*norm*M < den*2**120 and 2*(err*2**168+norm*d)<den*2**48,"box")
    print("PASS",flush=True)

def refine(z,cols):
    z=[round(x*D) for x in z]+[0]
    v,e=chart(z)
    z[-1]=-v[4]//D**(e-1)
    cols=sorted(cols+[40])
    for _ in range(5):
        b,J,d=data(z,cols)
        A=preconditioner(J,d)
        for c,row in zip(cols,A):
            z[c]-=dot(row,b)//d
    return dict(z=z,cols=cols)

if __name__=="__main__":
    for path in sys.argv[1:]:
        cert=json.loads(Path(path).read_text())
        if path.startswith("correct42solution"):
            cert=refine(**cert)
            Path("exact42.json").write_text(json.dumps(cert,indent=1)+"\n")
        verify(**cert)

"""Exact proof of regular monic targets for the duplicate 44 chart."""
import regverify as r
from regverify import check,plus,prod,mono,Jet,dot,D,preconditioner
from math import comb
from pathlib import Path
import sys,json

rows=[3,*range(5,43)]
r.N=N=len(rows)
def chart(z,major=False):
    b=[mono(i) for i in [0,1,2,4]]
    C=mono(8)
    for x,i in zip(z,[6,5,3]):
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
    b.append(prod(fac(3),fac(4)))
    M,U,A,B,T=fac(5),fac(4),low(),low(),([next(weights)],1)
    sn=([1 if major else -1],0)
    H=plus(prod(M,U),prod(A,B))
    E=plus(plus(prod(M,M),prod(sn,prod(A,A))),prod(T,plus(prod(U,U),prod(sn,prod(B,B)))))
    b.extend([H,E])
    q=prod(fac(6),fac(7))
    for a in b[4:]:
        q=plus(q,prod(([next(weights)],1),a))
    check(next(weights,None) is None,"number of parameters")
    return q

def target(k,s,d):
    if k==43:
        check(d%32**44==0,"scale")
        return [(-1)**(44-i)*(comb(44,i)-44*comb(43,i))*(d//32**(44-i)) for i in rows]
    check(k in rows and s in (1,-1),"target")
    return [s*d*(i==k) for i in rows]

def data(k,s,z):
    v,e=chart(z)
    d=D**e
    check(len(v)==45 and v[44]==d and v[43]==0,"leading and centered")
    jac=[]
    for c in range(N):
        w,h=chart([Jet(x,D*(i==c)) for i,x in enumerate(z)])
        check(h==e,"derivative scale")
        check(all(w[i].a==v[i] for i in rows),"jet mismatch")
        jac.append([w[i].b for i in rows])
    return [v[i]-y for i,y in zip(rows,target(k,s,d))],list(zip(*jac)),d

def verify(k,s,z):
    check(len(z)==N and all(type(x)==int for x in z),"coordinates")
    check(z[23]*2**100>D,"T strictly positive")
    b,J,d=data(k,s,z)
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
    print(f"degree 44  k={k:2d}  sign={s:2d}  log2 bounds",*vals,flush=True)
    check(2**168*err<=den,"center displacement")
    check(norm<=D*2**40,"preconditioner norm")
    check(4*defect<=den,"linear defect")
    check(M<=d*2**72,"Taylor majorant")
    check(8*norm*M < den*2**120 and 2*(err*2**168+norm*d)<den*2**48,"box")
    print("PASS",flush=True)
def convert(w):
    x=w["z"].copy()
    t=(x[19]+x[23]-x[11]-x[15])/4
    for j in range(4):
        a,b,c,d=(w["z"][i+j] for i in [8,12,16,20])
        x[8+j]=(a+b+c+d)/4
        if j<3:x[12+j]=(c+d-a-b)/(4*t)
        x[15+j]=(a-b+c-d)/4
        x[19+j]=(a-b-c+d)/(4*t)
    x[23]=t*t
    x[34]-=2*t
    x[37]-=2*t*x[38]
    return dict(k=w["k"],s=w["s"],z=x)

def refine(k,s,z):
    z=[round(x*D) for x in z]
    for _ in range(4):
        b,J,d=data(k,s,z)
        A=preconditioner(J,d)
        for c,row in enumerate(A):
            z[c]-=dot(row,b)//d
    return dict(k=k,s=s,z=z)
if __name__=="__main__":
    for path in sys.argv[1:]:
        cert=json.loads(Path(path).read_text())
        if isinstance(cert,list):
            cases=[(k,s) for k in rows+[43] for s in ([1,-1] if not k%2 else [1])]
            check([(c["k"],c["s"]) for c in cert]==cases,"case set")
            for c in cert:verify(**c)
            print(f"Verified {len(cert)} regular neighborhoods for degree 44.")
            continue
        if path.startswith("dup-"):cert=convert(cert)
        if not path.startswith("exact-"):
            cert=refine(**cert)
            Path("exact-"+path[4:] if path.startswith("dup-") else "exact-"+path[5:]).write_text(json.dumps(cert))
        verify(**cert)

"""Integer-only verification of two scalar residue tests on a diagonal conic.
Run python3 code/diag_phase_border.py with assertions enabled. No files, third-party tools or
pseudorandom inputs are used. No multiplicity or ED count is inferred by
specializing the datum to positive characteristic.
"""
import math
import resource
import sys
import time

if not __debug__:
    raise ValueError('Please enable assertions')

def inv(z):
    return pow(z,-1,p)

def sqrt(z):
    return next(u for u in range(p) if (u*u-z)%p==0)

def tr(A):
    return list(map(list,zip(*A,strict=True)))

def mul(A,B):
    T=tr(B)
    return [[sum(a*b for a,b in zip(x,y,strict=True))%p for y in T] for x in A]

def scale(k,A):
    return [[k*x%p for x in r] for r in A]

def plus(A,B):
    return [[(x+y)%p for x,y in zip(a,b,strict=True)] for a,b in zip(A,B,strict=True)]

def minus(A,B):
    return plus(A,scale(-1,B))

def vs(A,B):
    return tr(tr(A)+tr(B))

def dot(A,B):
    return sum(sum(x*y for x,y in zip(a,b,strict=True)) for a,b in zip(A,B,strict=True))%p

def diag(d):
    return [[x%p if i==j else 0 for j in range(len(d))] for i,x in enumerate(d)]

def rect(n,m):
    return [[0]*m for _ in range(n)]

def sym(A):
    return plus(A,tr(A))

def short(A):
    return [A[0][0],A[0][1],A[1][1]]

def solve(A,B):
    n=len(A)
    M=vs(A,B)
    for k in range(n):
        j=next(j for j in range(k,n) if M[j][k])
        M[k],M[j]=M[j],M[k]
        M[k]=[x*inv(M[k][k])%p for x in M[k]]
        for i in range(n):
            if i!=k:
                M[i]=[(x-M[i][k]*y)%p for x,y in zip(M[i],M[k],strict=True)]
    return [r[n:] for r in M]

def pivots(A):
    M=[r[:] for r in A]
    ids=[]
    d=1
    for k in range(len(M[0])):
        i=len(ids)
        j=next((j for j in range(i,len(M)) if M[j][k]%p),None)
        if j is None:
            continue
        if i!=j:
            d=-d
            M[i],M[j]=M[j],M[i]
        d=d*M[i][k]%p
        ids.append(k)
        c=inv(M[i][k])
        for j in range(i+1,len(M)):
            x=M[j][k]*c%p
            if x:
                M[j]=[(u-x*v)%p for u,v in zip(M[j],M[i],strict=True)]
    return ids,d

def det(A):
    I,d=pivots(A)
    assert len(I)==len(A)
    return d

def minor(A,I):
    return [[A[i][j] for j in I] for i in I]

def generators():
    for i in range(8):
        for j in range(i,8):
            S=rect(8,8)
            S[i][j]=S[j][i]=1
            yield mul(J,S),rect(8,8)
    for k in range(2):
        for i in range(4):
            for j in range(i if k else i+1,4):
                E,R=rect(4,4),rect(4,4)
                E[i][j]=1
                if k:
                    E[j][i]=1
                    B=vs(R,E)+vs(scale(-1,E),R)
                else:
                    E[j][i]=p-1
                    B=vs(E,R)+vs(R,E)
                assert mul(B,J)==mul(J,B) and sym(B)==rect(8,8)
                yield rect(8,8),B

def border(A,W,C,N,Cstar,a0):
    P=[]
    grad=[]
    tang=[]
    dual=[]
    for Y,B in generators():
        # Lie derivative on a matrix X is Y X - X B.
        M=sym(Y)
        E=plus(mul(tr(Y),D),mul(D,B))
        P.append(short(sym(mul(tr(A),mul(Y,A)))))
        grad.append(-dot(E,Cstar)%p)
        dW=minus(mul(Y,W),mul(W,B))
        dC=minus(mul(Y,C),mul(C,B))
        dN=minus(mul(Y,N),mul(N,B))
        assert not (dot(dW,minus(C,D))+dot(dC,W))%p
        assert not (dot(dW,N)+dot(dN,W)+dot(dC,C))%p
        tang.append((dW,dC))
        dual.append((minus(mul(M,C),E),mul(M,W)))
    H=[[(dot(r,X)+dot(s,Y))%p for X,Y in tang] for r,s in dual]
    assert H==tr(H) and len(H)==52 and len(pivots(P)[0])==3
    B=vs(H,P)+vs(tr(P),rect(3,3))
    grad+=3*[0]
    Q=vs(B,tr([grad]))+[grad+[a0]]
    ids,_=pivots(B)
    assert len(ids)==28 and len(pivots(Q)[0])==29
    b=det(minor(B,ids))
    q=det(minor(Q,ids+[len(B)]))
    return b,q,q*inv(2*b)%p

def conic(t):
    U=plus(U0,scale(t,mul(V,K)))
    assert mul(tr(U),U)==rect(2,2) and mul(tr(U),V)==I
    return U

def test(t,trace):
    U=conic(t)
    n,m=mul(c,U),mul(c,V)
    A=n+scale(e,n)
    R1=mul(b,n)+scale(e,mul(a,n))
    R2=scale(-1,mul(J,R1))
    R3=scale(-1,mul(b,m))+scale(-e,mul(a,m))
    R4=mul(J,R3)
    Lp=vs(n,scale(-inv(2),mul(ab,n)))
    Lm=scale(e*inv(2),solve(tr(Lp),vs(O,I)+vs(I,O)))
    L2=tr(tr(Lp)[2:])+scale(e,tr(tr(Lp)[2:]))
    L3=tr(tr(Lm)[:2])+scale(-e,tr(tr(Lm)[:2]))
    L4=tr(tr(Lm)[2:])+scale(-e,tr(tr(Lm)[2:]))
    F=mul(tr(U),mul(ab,U))
    T=mul(tr(U),mul(bb,U))
    H=mul(tr(U),mul(ab,V))
    M=scale(e,solve(F,T))
    E=scale(2,solve(F,H))
    S=scale(inv(2*e),mul(F,solve(T,F)))
    J0=[[1,0],[0,0]]
    J1=[[0,1],[1,0]]
    J2=[[0,0],[0,1]]
    R=tr([short(sym(mul(M,Y))) for Y in [J0,J1,J2]])
    rhs=short(sym(scale(-1,E)))
    if trace:
        assert len(pivots(R)[0])==2 and len(pivots(vs(R,tr([rhs])))[0])==3
        Theta=solve(M,K)
        assert Theta==tr(Theta) and sym(mul(M,Theta))==O
        Z=O
    else:
        [[x],[y],[z]]=solve(R,tr([rhs]))
        Z=[[x,y],[y,z]]
        assert sym(plus(mul(M,Z),E))==O
    W=mul(A,mul(K,tr(R1)))
    N=mul(L4,mul(K,tr(R4)))
    X=plus(L2,mul(L3,S))
    C=plus(mul(minus(mul(X,Z),L3),tr(R2)),mul(X,tr(R3)))
    Y=[W,C,N]
    for k in range(5):
        f=rect(8,8)
        for i in range(3):
            if 0<=k-i<3:
                f=plus(f,mul(tr(Y[i]),mul(J,Y[k-i])))
        assert f==(J if k==2 else rect(8,8))
    if trace:
        Cstar=mul(mul(X,Theta),tr(R2))
        a0=0
    else:
        Cstar=C
        a0=2*dot(minus(C,D),N)%p
    return border(A,W,C,N,Cstar,a0)

def disc(d):
    x,y,z,w=d
    return (x-z)*(y-w),(x-y)*(z-w)

def mix(d,q):
    w=[x+y for x,y in zip(d,q,strict=True)]
    return tuple(a-b-c for a,b,c in zip(disc(w),disc(d),disc(q),strict=True))

def equations(t):
    x,y=t*t+4,t*t-4
    def value(r):
        return (r[0]*x*x-r[1]*y*y)%p,4*t*(r[0]*x-r[1]*y)%p
    f,df=value(disc(prod))
    q,dq=value(disc(sq))
    m,dm=value(mix(prod,sq))
    l,dl=value(mix(sq,[x*x for x in prod]))
    num=(2*(dm*f-m*df)*q*q+(dl*q-l*dq)*f*f)%p
    return f,q,m,dm,num

start=time.perf_counter()
print('Python',sys.version.split()[0])
prod=[2,10,33,52]
sq=[5,29,130,185]
for p,trace,count in [(373,True,4),(4201,False,8)]:
    assert all(p%r for r in range(2,math.isqrt(p)+1))
    e=sqrt(-1)
    K=[[0,p-1],[1,0]]
    U0=[[1,0],[0,p-1],[0,e],[p-e,0]]
    V=scale(inv(2),mul(diag([1,1,-1,-1]),U0))
    I=diag([1,1])
    O=rect(2,2)
    c=diag([inv(sqrt(d)) for d in (3,21,112,153)])
    a,b=diag([1,2,3,4]),diag([2,5,11,13])
    D=diag([1,2,3,4,2,5,11,13])
    J=vs(rect(4,4),diag([1]*4))+vs(diag([-1]*4),rect(4,4))
    ab,bb=diag(prod),diag(sq)
    roots=[]
    for t in range(p):
        f,q,m,dm,num=equations(t)
        if trace:
            if m==0:
                assert dm*num*f*q%p
                roots.append(t)
        elif num==0 and t*(t**4-16)%p:
            assert m*f*q%p
            roots.append(t)
    assert len(roots)==count
    print('trace' if trace else 'stationary','prime',p,'i',e)
    print('angle 28-minor 29-minor scalar')
    for t in roots:
        b0,q0,value0=test(t,trace)
        assert b0 and q0 and value0
        print(t,b0,q0,value0)
print('seconds',time.perf_counter()-start)
print('peak RSS (Darwin bytes, Linux KiB)',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

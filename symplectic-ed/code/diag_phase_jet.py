"""Quartic critical value at an ordinary marked line. No external data.
Arithmetic uses Python integers modulo 1009. FLINT supplies pivot inverses.
The block order is (a1,a2,b1,b2,a3,a4,b3,b4).
"""
import resource
import sys
import time
import flint
import numpy as np
from flint import nmod_mat
if not __debug__:
    raise ValueError("Please enable assertions")
P=1009
assert flint.fmpz(P).is_prime()
iv=lambda x: pow(int(x),-1,P)
e=next(r for r in range(P) if (r*r+1)%P==0)
a2=iv(2)
eye=lambda n:np.eye(n,dtype=object)
zero=lambda n:0*eye(n)
def sym(a):return (a+a.T)%P
def piv(A):
    a=A.copy()%P
    k=0
    ans=[]
    for i in range(a.shape[1]):
        r=np.flatnonzero(a[k:,i])
        if not len(r):continue
        a[[k,k+r[0]]]=a[[k+r[0],k]]
        a[k]=a[k]*iv(a[k,i])%P
        a[k+1:]=(a[k+1:]-a[k+1:,i,None]*a[k])%P
        ans.append(i)
        k+=1
    return ans
def inv(A):
    R=np.array(nmod_mat(A.tolist(),P).inv().table(),dtype=np.int64).astype(object)
    assert np.array_equal(A@R%P,eye(len(A)))
    return R
def decomp(A):
    m,n=A.shape
    cols=piv(A)
    rows=piv(A[:,cols].T)
    M=eye(n)[:,cols]
    N=eye(n)[:,[i for i in range(n) if i not in cols]]
    N=(N-M@inv(A[rows]@M)@A[rows]@N)%P
    assert np.all(A@N%P==0)
    return M,N
def dot(x,y):return int(np.sum(x*y))%P
def dbl(X,Y):
    return np.block([[X,np.zeros_like(X)],[np.zeros_like(Y),Y]])%P
j=np.block([[zero(2),eye(2)],[-eye(2),zero(2)]])
J=dbl(j,j)
def frame(A,C,n,h):
    m=e*h%P
    a,b=[(A+i*iv(A*n*n))*a2%P for i in [-1,1]]
    c,d=[(C+i*iv(C*h*h))*a2%P for i in [-1,1]]
    D=np.diag(np.array([a,c,b,d],dtype=object))
    x,y=a*b%P,c*d%P
    f,g=e*iv(n*(y-x))%P,-e*iv(m*(y-x))%P
    top=np.array([[n,-x*n*a2,f,y*f*a2],[m,-y*m*a2,g,x*g*a2]])%P
    top=top.astype(object)
    L=np.vstack((top,top@np.diag([e,e,-e,-e])))%P
    B=np.array([b*n,d*m,e*a*n,e*c*m],dtype=object)%P
    C=B*[1,-1,1,-1]
    R=np.column_stack((B,-j@B,-C*a2,-j@C*a2))%P
    M=inv(L)@D@R%P
    z,s=(-M[1,2]*iv(M[1,1]))%P,(-M[2,1]*iv(M[1,1]))%P
    o=0
    F=np.array([[0]*4,[0,z,1,0],[o,s*z-1,s,0],[0]*4])%P
    X=np.array([[0]*4]*3+[[0,z*o,o,1]])%P
    return D,L,R,F,X
def base():
    p=frame(2,3,1,2)
    q=frame(5,7,3,5)
    D,L,R,F=[dbl(p[i],q[i]) for i in range(4)]
    K=zero(4)
    K[0,0]=1
    off=lambda x,y:np.block([[zero(4),-y],[x,zero(4)]])
    W,C,Z=[L@A@R.T%P for A in (off(K,K),F,off(p[4],q[4]))]
    for i in range(5):
        X=[W,C,Z]
        assert (sum(X[j].T@J@X[i-j] for j in range(3) if 0<=i-j<3)%P==(J if i==2 else 0)).all()
    print("prime",P,"i",e,"diagonal in grouped order",D.diagonal())
    return D,W,C,Z
def algebra():
    out=[]
    for k in range(2):
        for i in range(8):
            for j in range(i,8):
                z=zero(8)
                z[i,j]=z[j,i]=1
                a=[zero(8),zero(8)]
                a[k]=J@z%P
                out.append(a)
    return np.array(out)
def op(z,x):
    return (z[...,0,:,:]@x+x@z[...,1,:,:].swapaxes(-1,-2))%P
def basis(M,G):return (M.T@G.reshape(len(G),-1)%P).reshape(-1,2,8,8)
def jets(D,W,C,Z):
    G=algebra()
    T=lambda G,X:op(G,X).reshape(len(G),-1).T
    R=np.column_stack((W.flatten(),T(G,W)))
    assert len(piv(R))==26
    print("leading rank",len(piv(R)))
    _,ker=decomp(T(G,W))
    m=basis(ker,G)
    u=T(m,C)
    ix=piv(np.column_stack((R,u)))
    ix1=[i-1 for i in ix if 0<i<=72]
    ix2=[i-73 for i in ix if i>72]
    print("chart widths",len(ix1),len(ix2))
    G=np.concatenate((G[ix1],m[ix2]))
    assert len(G)==35 and len(ix1)==25
    A,B,H=[op(G,Y) for Y in (W,C,Z)]
    def bil(U,V):return U.reshape(len(G),64)@V.reshape(len(G),64).T%P
    def grad(X,A):return A.reshape(-1,64)@X.flatten()%P
    def hess(X,A):
        T=op(G[:,None],A[None])
        return a2*sym((T*X).sum((2,3)))%P
    H0=(bil(A,A)+hess(W,A))%P
    H1=(sym(bil(A,B))+hess(C-D,A)+hess(W,B))%P
    assert np.all(grad(W,A)==0) and np.all((grad(C-D,A)+grad(W,B))%P==0)
    g2=(grad(Z,A)+grad(C-D,B)+grad(W,H))%P
    U,K=decomp(H0)
    B0,T0=decomp(K.T@H1@K%P)
    V=K@B0%P
    T=K@T0%P
    assert (U.shape[1],V.shape[1],T.shape[1])==(6,22,7)
    print('Hessian widths',U.shape[1],V.shape[1],T.shape[1])
    v=-V@inv(V.T@H1@V%P)@V.T@g2%P
    assert np.all(T.T@g2%P==0)
    print('g2 compat','v length',len(v))
    normal=basis(U,G)
    M=inv(U.T@H0@U%P)
    # Restrict to the first-order transverse solution, then eliminate the six Gram variables.
    def red(c):
        z=(c@G.reshape(35,-1)%P).reshape(2,8,8)
        S=op(z,W)
        A1=(C+S)%P
        A2=(Z+op(z,C)+a2*op(z,S))%P
        A3=(op(z,Z)+a2*op(z,op(z,C))+iv(6)*op(z,op(z,S)))%P
        A4=(a2*op(z,op(z,Z))+iv(6)*op(z,op(z,op(z,C)))+iv(24)*op(z,op(z,op(z,S))))%P
        f3=(dot(W,A3)+dot(A1-D,A2))%P
        f4=(dot(W,A4)+dot(A1-D,A3)+a2*dot(A2,A2))%P
        b=op(normal,W)
        b1=(op(normal,C)+a2*(op(normal,S)+op(z,b)))%P
        b2=(op(normal,Z)+a2*(op(normal,op(z,C))+op(z,op(normal,C)))+iv(6)*(op(normal,op(z,S))+op(z,op(normal,S))+op(z,op(z,b))))%P
        r=(grad(W,b2)+grad(A1-D,b1)+grad(A2,b))%P
        return f3,(f4-a2*(r@M@r%P))%P
    def val(x):
        f3,f4=red((v+T@x)%P)
        assert f3==0,f3
        return int(f4)
    n=T.shape[1]
    zero0=np.zeros(n,dtype=object)
    f=val(zero0)
    E=eye(n)
    b=np.array([a2*(val(z)-val(-z))%P for z in E])
    Q=np.array([[(val(z+w)-val(z)-val(w)+f)%P for z in E] for w in E])
    print('Q rank',len(piv(Q)),'constant',f,'b',b)
    assert len(piv(Q))==n
    for y in [np.arange(n),np.arange(n)**2,np.arange(n)**3+1]:
        assert val(y)==(f+b@y+a2*(y@Q@y%P))%P
    result=val(-inv(Q)@b%P)
    assert result==531
    print('critical coefficient',result)
if __name__=='__main__':
    start=time.perf_counter()
    print("Python",sys.version.split()[0],"NumPy",np.__version__,"python-flint",flint.__version__)
    jets(*base())
    print('seconds',time.perf_counter()-start)
    print('peak RSS (Darwin bytes, Linux KiB)',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

"""Weighted minors near an extremal bipartite P0 limit."""
import numpy as np
import ctypes as ct
import search as sr
from time import perf_counter
from scipy.optimize import minimize

lib=ct.CDLL(str(sr.Path(sr.__file__).with_name('minors.so').resolve()))
lib.calc_all.argtypes=[ct.c_int,sr.ptr,sr.ptr]
lib.calc_all.restype=None
lib.reverse_all.argtypes=[ct.c_int,sr.ptr,sr.ptr,sr.ptr,sr.ptr]
lib.reverse_all.restype=None

def masks(n):
    u,w=2**n-1,[[],[]]
    for i in range(1<<(2*n)):
        a=i&u
        b=i>>n
        w[0].append((a^b).bit_count() if a!=b else 2*(a.bit_count()%2))
        w[1].append(0 if a.bit_count()%2==b.bit_count()%2==0 else 2)
    return np.array(w)

def score(A,weight,beta):
    n=len(A)
    A=np.ascontiguousarray(A)
    g=np.zeros_like(A)
    y=np.empty(1<<n)
    lib.calc_all(n,A,y)
    w=y*weight
    neg=np.minimum(w-beta,0.)
    lib.reverse_all(n,A,y,neg*weight,g)
    return (neg@neg)/2,g,w.min(),(w<=0).sum()

def model(x,K,t):
    m=len(K)
    X,B,C,Y=x.reshape(4,m,m)
    return np.block([[X*t,np.eye(m)+B*t*t],[K+C*t*t,Y*t]])

def run(m,seed):
    rng=np.random.default_rng(seed)
    start=perf_counter()
    I=np.eye(m)
    K=rng.normal(size=(m,m))
    K=(K-K.T)/(2*m)**.5
    if seed%4==0:
        K=np.triu(np.ones((m,m)),1)
        K=K-K.T
    if seed%4==1:
        P=np.linalg.qr(K)[0]
        K=P@np.kron(np.eye(m//2),[[0.,1.],[-1.,0.]])@P.T
    X=I-.05*K
    x=np.stack([X,K,-I*.25,X]).ravel()
    x+=rng.normal(size=x.shape)*rng.uniform(.02,.55)
    deg=masks(m)
    scale=np.ones_like(deg,dtype=float)
    def obj(x):
        A=model(x,K,t)
        v,g,_,_=score(A,scale[0],r)
        u,h,_,_=score(A@A,scale[1],r)
        G=g+A.T@h+h@A.T
        grad=np.array([G[:m,:m]*t,G[:m,m:]*(t*t),G[m:,:m]*(t*t),G[m:,m:]*t]).ravel()
        return v+u+eps*(x@x),grad+2*eps*x
    for t,r,eps in ((.35,.08,.005),(.18,.01,.0001),(.13,.0005,1.e-7),(.11,.00001,1.e-10)):
        scale=t**(-deg)
        if seed==90 and t==.35:
            v=rng.normal(size=x.shape)
            dt=1.e-6
            slope=(obj(x+dt*v)[0]-obj(x-dt*v)[0])/(2*dt)
            assert abs(slope-obj(x)[1]@v)<1.e-4*max(1,abs(slope))
        ans=minimize(obj,x,jac=True,method='L-BFGS-B',
                 options=dict(maxiter=800,ftol=1e-16,gtol=1e-11,maxcor=35))
        x=ans.x
        A=model(x,K,t)
        v,g,u,d=score(A,scale[0],r)
        v2,g2,u2,d2=score(A@A,scale[1],r)
        w=np.linalg.eigvals(A).real
        print(2*m,seed,perf_counter()-start,t,ans.nit,u,u2,d,d2,(w<0).sum(),w.min(),np.linalg.cond(A),flush=True)
        if min(u,u2)>0 and w.min()<0:
            from similarity import allmin
            if np.min(allmin(A))>0:
                np.savetxt(f'bipartite-{2*m}-{seed}.txt',A,fmt='%.17g')
                return True
if __name__=='__main__':
    for seed in range(90,140):
        for m in (4,6):
            if run(m,seed):quit()

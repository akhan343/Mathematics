"""Structured and perturbed starts, normalized squared defects and smooth
logarithmic penalty. Unknown eigenplane and fixed unit unstable pair."""
from time import perf_counter
import numpy as np
from scipy.optimize import minimize
from search import plane
from similarity import allmin
from pathlib import Path
import ctypes as ct

lib=ct.CDLL(str(Path(__file__).with_name('minors.so').resolve()))
ptr=np.ctypeslib.ndpointer(np.float64,flags="C_CONTIGUOUS")
lib.calc_all.argtypes=[ct.c_int,ptr,ptr]
lib.calc_all.restype=None
lib.reverse_all.argtypes=[ct.c_int,ptr,ptr,ptr,ptr]
lib.reverse_all.restype=None

def terms(A,order,r,kind):
    n=len(A)
    if A.shape!=(n,n) or not 1<=n<=15: raise ValueError("bad matrix size")
    m=np.zeros(1<<n)
    lib.calc_all(n,A,m)
    q=np.exp(order*np.log(max(abs(m[-1]),1.e-4)))
    y=m/q
    if kind==0:
        defect=np.minimum(y-r,0)
        f=.5*defect@defect
        g=defect
    elif kind==1:
        # Relaxed log barrier, quadratically extended to the left of r.
        small=np.minimum(y/r-1,0.)
        f=(-np.log(np.maximum(r,y))-small+.5*small**2).sum()
        g=(small-1)/np.maximum(r,y)
    else:
        # Smooth negative-part penalty
        h=np.logaddexp(0,-y/r)
        f=r*h.sum()
        g=np.expm1(-h)
    pen=np.minimum(m[-1]-.1,0.)
    d=g/q
    if abs(m[-1])>1.e-4:d[-1]-=g@(y*order)/m[-1]
    d[-1]+=100*pen
    G=np.zeros_like(A)
    lib.reverse_all(n,A,m,d,G)
    return f+50*pen**2,G

def start(n,seed):
    rng=np.random.default_rng(seed)
    j=seed%10
    T=np.roll(np.eye(n),1,axis=1)
    if n%2==0:T[-1]*=-1
    I=np.eye(n)
    if j==0: B=T+.03*I
    if j==1: B=T+np.triu(rng.normal(size=(n,n)))*.31
    if j==2: B=.2*I+np.linalg.matrix_power(T,3)
    if j==3: B=I.copy(); B[-1]=rng.uniform(-1,1,n); B+=T
    if j==4: B=I+np.outer(rng.normal(size=n),rng.normal(size=n))*.8
    if j==5: B=np.diag(np.geomspace(.125,8,n))+.1*T
    if j==6: B=np.kron(np.eye((n+1)//2),np.array([[1.,-.6],[.6,1.]]))[:n,:n]+T*.35
    if j==7: B=I+rng.normal(size=(n,n))*(rng.random((n,n))<.22)
    if j==8:
        B=I.copy(); B[:3,:3]=np.roll(I[:3,:3],1,axis=1); B+=.1*T
    if j==9:
        B=I.copy(); B[:5,:5]=np.array([[3,-20,1,3,-8],[0,4,6,-3,-16],[-6,1,6,-16,2],
                                          [18,7,-1,46,-12],[0,-7,-17,9,46]])/12
    theta=np.pi*rng.uniform(.5+.52/n,1-1.02/n)
    t=np.arange(n)*np.pi/n+rng.normal(size=n)*rng.uniform(.03,.4)
    return B,t,theta,rng

def run(n,seed):
    t0=perf_counter()
    B,t,theta,rng=start(n,seed)
    order=np.array([i.bit_count()/n for i in range(1<<n)])
    x=np.r_[B.ravel(),t]
    def obj(x):
        A,back=plane(np.r_[x,np.cos(theta),np.sin(theta)],n)
        y,d=terms(A,order,r,kind)
        u,h=terms(A@A,order,r,kind)
        G=d+A.T@h+h@A.T
        return y+u+eps*(A*A).sum(),back(G+2*eps*A)[:-2]
    best=np.inf
    for stage,(r,eps,kind) in enumerate([(.1,.025,1),(.04,.002,0),(.004,.0001,2),(.0001,1.e-7,0)]):
        if stage==2:x+=rng.normal(size=len(x))*.045
        res=minimize(obj,x,jac=True,method='L-BFGS-B',options=dict(ftol=1.e-14,gtol=1.e-10,maxiter=300,maxcor=30))
        x=res.x
        A=plane(np.r_[x,np.cos(theta),np.sin(theta)],n)[0]
        vals=allmin(A)
        w,v=np.min(vals.reshape(2,-1),axis=1)
        print(n,seed,round(time:=perf_counter()-t0,5),stage,res.nit,theta,w,v,np.linalg.cond(A),flush=True)
        if min(w,v)>1.e-9:
            np.savetxt(f'basin-{n}-{seed}.txt',A)
            return True
    return False
if __name__=='__main__':
    for seed in range(100,200):
        for n in range(5,11):
            if run(n,seed):quit()

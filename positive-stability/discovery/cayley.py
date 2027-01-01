"""Counterexample search using the signed determinant arrays of the Cayley transform."""
from search import plane,ptr
from pathlib import Path
import numpy as np,ctypes as ct
from scipy.optimize import minimize
from time import perf_counter
loss=ct.CDLL(str(Path(__file__).with_name("signed.so").resolve())).signed_loss
loss.argtypes=[ct.c_int,ptr,ptr,ct.c_double,ptr]
loss.restype=ct.c_double

def signed(M,r):
    n=len(M)
    if not 1<=n<=15 or M.shape!=(n,n): raise ValueError
    g=np.zeros_like(M,order='C')
    worst=np.zeros(1)
    y=loss(n,np.ascontiguousarray(M),g,r,worst)
    return y,g,worst.item()

def obj(x,n,r,eps,form,details=False):
    B=x[:-n-1].reshape(n,n)
    if form==1:B=(B-B.T)*.5
    X,pull=plane(np.r_[B.ravel(),x[-n-1:-1],0.,x[-1]],n)
    if form==2:X=(X-X.T)*.5
    I=np.eye(n)
    R=np.linalg.inv(I+X@X)
    Y=2*X@R
    val,d,u=signed(X,r)
    val2,h,v=signed(Y,r)
    if details:return X,Y,u,v
    pen=eps*((Y*Y).sum()+(X*X).sum())
    H=(h+2*eps*Y)@R.T
    D=Y.T@H
    G=d+2*eps*X+2*H-X.T@D-D@X.T
    if form==2:G=(G-G.T)*.5
    grad=pull(G)
    if form==1:
        dB=grad[:n*n].reshape(n,n)
        dB[:]=(dB-dB.T)*.5
    return val+val2+pen,np.r_[grad[:-2],grad[-1]]

def run(n,seed):
    rng=np.random.default_rng(seed)
    ts=perf_counter()
    t=np.pi*np.arange(n)/n
    B=rng.normal(size=(n,n))*.24+rng.uniform(-.65,.65)*np.eye(n)
    if seed%4<2:
        B=np.triu(np.ones((n,n)),1)
        B=(B-B.T)*rng.uniform(.2,.95)
    t+=rng.normal(size=n)*rng.choice([.01,.15,.5])
    form=seed%2
    x=np.r_[B.ravel(),t,rng.uniform(1.6,2.6)]
    bounds=[(None,None)]*(len(x)-1)+[(1.25,3.5)]
    for r,e in ((.4,.01),(.03,.0001),(.001,1.e-7)):
        ans=minimize(obj,x,args=(n,r,e,form),method='L-BFGS-B',jac=True,bounds=bounds,
            options=dict(maxiter=450,ftol=1.e-15,gtol=1.e-10,maxcor=35))
        x=ans.x
        X,Y,u,v=obj(x,n,r,e,form,True)
        I=np.eye(n)
        A=np.linalg.solve(I-X,I+X)
        print(n,seed,perf_counter()-ts,form,r,ans.nit,x[-1],u,v,np.linalg.cond(A),np.linalg.eigvals(A).real.min(),flush=True)
        if min(u,v)>1.e-8:
            np.savetxt(f'cayley-{n}-{seed}.txt',A)
            return True
if __name__=='__main__':
    for seed in range(500,545):
        for n in (5,6,7,8,9,10,11):
            if run(n,seed):quit()

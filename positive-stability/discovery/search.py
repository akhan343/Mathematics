from pathlib import Path
import numpy as np, ctypes as ct
from scipy.optimize import minimize
import time,sys
loss=ct.CDLL(str(Path(__file__).with_name("minors.so").resolve())).loss
ptr=np.ctypeslib.ndpointer(np.float64,flags="C_CONTIGUOUS")
loss.argtypes=[ct.c_int,ptr,ptr,ct.c_double,ptr]
loss.restype=ct.c_double
def fg(A,r):
    if A.ndim!=2 or A.shape[0]!=A.shape[1] or not 1<=len(A)<=15: raise ValueError("bad matrix size")
    d=np.zeros_like(A)
    w=np.zeros(1)
    s=loss(len(A),A,d,r,w)
    return s,d,w.item()

def plane(x,n):
    t=x[n*n:-2]
    a,b=x[-2:]
    J=np.array([[a,b],[-b,a]])
    Q=np.stack((np.cos(t),np.sin(t)),axis=1)
    B=x[:n*n].reshape(n,n)
    U=np.linalg.inv(Q.T@Q)
    R=U@Q.T
    E=Q@J-B@Q
    A=B+E@R
    def back(G):
        H=G@R.T
        dB=G-H@Q.T
        dQ=H@J.T-A.T@H+dB.T@E@U
        dJ=Q.T@H
        return np.r_[dB.ravel(),dQ[:,1]*Q[:,0]-dQ[:,0]*Q[:,1],np.trace(dJ),dJ[0,1]-dJ[1,0]]
    return A,back

def run(n,seed,iters=400):
    t0=time.perf_counter()
    rng=np.random.default_rng(seed)
    scale=rng.choice([.03,.3,.7])
    t=(np.arange(n)+rng.normal(size=n)*scale)*np.pi/n
    B=np.eye(n)*rng.uniform(.6,1.4)+rng.normal(size=(n,n))*scale
    x=np.r_[B.ravel(),t,-.5,.86602540378]
    def obj(x):
        A,back=plane(x,n)
        s,d,w=fg(A,r)
        u,h,v=fg(A@A,r)
        return s+u+eps*(A*A).sum(), back(d+h@A.T+A.T@h+2*eps*A)
    for r,eps in [(.02,1e-4),(.001,1e-7)]:
        ans=minimize(obj,x,jac=True,method='L-BFGS-B',bounds=[(None,None)]*(len(x)-2)+[(-.8,-.24),(.8,1.05)],options=dict(ftol=1e-14,gtol=1e-10,maxiter=iters,maxcor=25))
        x=ans.x
        A,_=plane(x,n)
        w,v=[fg(M,r)[2] for M in (A,A@A)]
        print(n,seed,round(time.perf_counter()-t0,4),r,ans.nit,ans.fun,w,v,x[-2:],np.linalg.cond(A),flush=True)
        if min(w,v)>0:
            np.savetxt(f'candidate-{n}-{seed}.txt',A,fmt='%.17g')
            print(A,flush=True)
            return True
    return False
if __name__=='__main__':
    for seed in range(31,61):
        for n in range(4,11):
            if run(n,seed):sys.exit()

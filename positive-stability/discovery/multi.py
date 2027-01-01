import search as s
import numpy as np
from scipy.optimize import minimize
from time import perf_counter
def run(n,k,seed):
    rng=np.random.default_rng(seed)
    t=perf_counter()
    Q=np.linalg.qr(rng.normal(size=(n,n)))[0]
    B=np.eye(n)+rng.normal(size=(n,n))*rng.choice([0.02,.18,.45])
    B[:,:2*k]=0
    for i in range(k):
        B[2*i:2*i+2,2*i:2*i+2]=[[-.5,.866],[-.866,-.5]]
    def obj(x):
        C=x[:n*n].reshape(n,n)
        U=x[n*n:].reshape(n,n)
        V=np.linalg.inv(U)
        A=U@C@V
        y,d,w=s.fg(A,r)
        u,h,v=s.fg(A@A,r)
        G=d+h@A.T+A.T@h+2*eps*A
        dc=U.T@G@V.T
        for i in range(k):
            a,b=dc[2*i:2*i+2,2*i:2*i+2]
            dc[2*i,2*i]=a[0]+b[1]
            dc[2*i,2*i+1]=a[1]-b[0]
        return y+u+eps*(A*A).sum(),np.r_[dc.ravel(),((G@V.T)@C.T-A.T@G@V.T).ravel()]
    x0=np.r_[B.ravel(),Q.ravel()]
    bounds=[(None,None)]*len(x0)
    for i in range(k):
        for j in range(2*i,n):
            for h in range(2):
                idx=n*j+2*i+h
                bounds[idx]=(x0[idx],x0[idx])
        bounds[n*2*i+2*i]=(-.84,-.24)
        bounds[n*2*i+2*i+1]=(.75,1.12)
    # materialize lower row in each real block
    def realify(x):
        x=x.copy()
        for i in range(k):
            j=n*2*i+2*i
            x[j+n:j+n+2]=[-x[j+1],x[j]]
        return x
    for r,eps in [(.01,1.e-4),(.001,1.e-7)]:
        res=minimize(lambda x:obj(realify(x)),x0,jac=True,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=600,maxcor=25,ftol=1.e-14,gtol=1.e-10))
        x0=res.x
        x=realify(x0)
        U=x[n*n:].reshape(n,n)
        A=U@x[:n*n].reshape(n,n)@np.linalg.inv(U)
        w,v=[s.fg(M,r)[2] for M in (A,A@A)]
        print(n,k,seed,perf_counter()-t,r,res.fun,w,v,np.linalg.cond(U),flush=True)
        if min(w,v)>0:
            np.savetxt(f'multi-{n}-{seed}.txt',A)
            return True
if __name__=="__main__":
    for seed in range(12):
        for n in range(7,14):
            if run(n,2,seed):quit()

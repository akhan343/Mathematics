"""Mixed square-root branches. Nonorthogonal bases, paired and cone spectra."""
import numpy as np
from time import perf_counter
from scipy.optimize import minimize
from search import fg
from similarity import allmin

def run(n,mode,seed):
    start=perf_counter()
    rng=np.random.default_rng(seed)
    k=n//2
    # mode 0 repeats a single squared eigenpair with independent root signs.
    # mode 1 repeats it twice. Mode 2 leaves remaining orthogonal blocks free.
    m=(k,2,k)[mode]
    theta=rng.uniform(.19,.77)
    Q=np.linalg.qr(rng.normal(size=(n,n)))[0]
    if seed%2:Q=Q@np.diag(np.geomspace(1.,3.,n))@np.linalg.qr(rng.normal(size=(n,n)))[0]
    x=np.r_[Q.ravel(),np.full(m,theta),np.zeros(m)]
    def matrix(x):
        S=x[:n*n].reshape(n,n)
        R=np.linalg.inv(S)
        h=x[n*n:n*n+m]
        t=x[-m:]
        if mode==0:h=np.full(m,h[0]);t=np.zeros(m)
        if mode==1:h=np.full(m,h[0]);t=np.full(m,t[0])
        z=np.exp(t+1j*h)
        z[0]*=-1
        J=np.eye(n)
        for j,q in enumerate(z):
            J[2*j:2*j+2,2*j:2*j+2]=[[q.real,-q.imag],[q.imag,q.real]]
        A=S@J@R
        def grad(G):
            D=S.T@G@R.T
            C=J.T@D
            dh=np.diag(C,-1)[::2][:m]-np.diag(C,1)[::2][:m]
            dt=C.diagonal()[:2*m].reshape(m,2).sum(axis=1)
            if mode<2:
                dh=np.r_[dh.sum(),np.zeros(m-1)]
                dt=np.r_[dt.sum()*(mode==1),np.zeros(m-1)]
            return np.r_[((G@R.T)@J.T-A.T@G@R.T).ravel(),dh,dt]
        return A,grad
    def obj(x):
        A,grad=matrix(x)
        y,d,w=fg(A,r)
        u,h,v=fg(A@A,r)
        G=d+h@A.T+A.T@h+2*eps*A
        return y+u+eps*(A*A).sum(),grad(G)
    bounds=[(None,None)]*(n*n)+[(.01,1.43)]+[(-1.43,1.43)]*(m-1)+[(-1.8,1.8)]*m
    for r,eps in [(.03,1.e-4),(.0005,1.e-8)]:
        res=minimize(obj,x,jac=True,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=440,maxcor=30,ftol=1e-16,gtol=1e-11))
        x=res.x
        A=matrix(x)[0]
        p,q=allmin(A).reshape(2,-1).min(axis=1)
        print(n,mode,seed,r,perf_counter()-start,res.nit,p,q,np.linalg.cond(x[:n*n].reshape(n,n)),x[n*n:].tolist(),flush=True)
        if min(p,q)>1.e-9:
            np.savetxt(f'branch-{n}-{mode}-{seed}.txt',A)
            return True
if __name__=='__main__':
    for seed in range(20):
        for mode in range(3):
            for n in range(6,13,2):
                if run(n,mode,seed):quit()

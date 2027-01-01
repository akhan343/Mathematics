"""Normal roots of real skew-symmetric matrices, plus optional positive mode.
If the first power is P, adding a small identity to the square continues the
same branch and makes its symmetric part positive definite."""
import numpy as np
from scipy.optimize import minimize
from time import perf_counter
from search import fg

def run(n,seed):
    rng=np.random.default_rng(seed)
    t=perf_counter()
    k=n//2
    V=np.exp(2j*np.pi/n*np.outer(np.arange(n),np.arange(k)+(1-.5*(n%2==0))))
    sig=rng.choice([-1,1],k)
    sig[0]=1
    T=(V.T[:,:,None]*V.T[:,None,:].conj()*(np.r_[-1,np.ones(k-1)]+1j*sig)[:,None,None]).real*np.sqrt(2)/n
    if n%2:T=np.vstack((T,np.ones((1,n,n))/n))
    x=np.zeros(len(T)-1)
    def obj(x):
        d=np.exp(np.r_[0,x])
        A=np.einsum('i,ijk->jk',d,T)
        y,g,w=fg(A,r)
        return y+eps*(A*A).sum(),(d*np.einsum('ijk,jk->i',T,g+2*eps*A))[1:]
    for r,eps in [(.01,1.e-5),(.00001,1.e-11)]:
        res=minimize(obj,x,jac=True,method="L-BFGS-B",bounds=[(-2,2)]*len(x),
            options=dict(maxiter=250,maxcor=20,ftol=1.e-20,gtol=1.e-12))
        x=res.x
        A=np.einsum('i,ijk->jk',np.exp(np.r_[0,x]),T)
        w=fg(A,r)[2]
        print(n,seed,perf_counter()-t,r,res.nit,w,sig.tolist(),x.tolist(),flush=True)
        if w>0:
            np.savetxt(f'root-{n}-{seed}.txt',A)
            return True
if __name__=='__main__':
    for n in range(5,16):
        for seed in range(min(64,2**(n//2))):
            if run(n,seed):quit()

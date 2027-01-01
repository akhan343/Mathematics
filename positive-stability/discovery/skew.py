import numpy as np
from time import perf_counter
import search as s
from scipy.optimize import minimize

def run(n,seed,anti=True,mode=0):
    rng=np.random.default_rng(seed)
    t=perf_counter()
    # rounded amplitudes and continuous phases (negative determinant shift for even orders)
    k=n//2
    assert (n%2==0)==anti
    freqs=2*np.pi*(np.arange(n)+.5*anti)/n
    V=np.exp(1j*np.outer(np.arange(n),freqs))
    T=(V.T[:,:,None]*V.T[:,None,:].conj())[int(not anti):int(not anti)+k]/n
    T=np.concatenate((2*T.real,-2*T.imag,np.ones((n%2,n,n))/n))
    if mode==0:
        x=np.r_[np.ones(k),np.zeros(k),[1.]*(n%2)]
        x[0]=-.5
        x[k]=.866
        x+=rng.normal(size=n)*rng.choice([.07,.25,.6])
    else:
        w=freqs[int(not anti):int(not anti)+k]*rng.uniform(.6,1.3)
        j=np.argmin(abs(w-2.2))
        w[[j,0]]=w[[0,j]]
        T[[j,0]]=T[[0,j]]
        T[[j+k,k]]=T[[k,j+k]]
        x=np.r_[np.cos(w),np.sin(w),[1.]*(n%2)]+rng.normal(size=n)*.1
    def obj(x):
        A=np.einsum('i,ijk->jk',x,T)
        y,d,w=s.fg(A,r)
        u,h,v=s.fg(A@A,r)
        G=d+h@A.T+A.T@h+2*eps*A
        return y+u+eps*(A*A).sum(),np.einsum('ijk,jk->i',T,G)
    bounds=[(-1.4,1.5)]*n
    bounds[0]=(-1.,-.2)
    bounds[k]=(.5,1.1)
    for r,eps in [(.02,2.e-4),(.001,1.e-7)]:
        res=minimize(obj,x,jac=True,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=300,maxcor=20,ftol=1.e-14,gtol=1.e-10))
        x=res.x
        A=np.einsum('i,ijk->jk',x,T)
        w,v=[s.fg(M,r)[2] for M in (A,A@A)]
        print(n,mode,seed,perf_counter()-t,r,res.fun,w,v,res.nit,list(map(float,x)),flush=True)
        if min(w,v)>0:
            np.savetxt(f'skew-{n}-{seed}.txt',A)
            return True
if __name__=="__main__":
    for seed in range(31,61):
        for n in range(4,15):
            if run(n,seed,n%2==0,seed%2):quit()

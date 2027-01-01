"""Search for an unstable P-matrix whose square admits a rank-one P correction.
Such a matrix is necessary after a single deletion from an MF-31 counterexample.
It would not by itself answer MF-31.
"""
import numpy as np
from scipy.optimize import minimize
from time import perf_counter
from pairs import model
from cayley import signed
from search import fg

def transform(B):
    I=np.eye(len(B))
    R=np.linalg.inv(I+B)
    X=I-2*R
    return X,lambda G:2*R.T@G@R.T

def score(B,t,mode):
    if mode==0:
        return fg(B,t)
    X,pull=transform(B)
    val,G,m=signed(X,t)
    return val,pull(G),m

def run(n,k,seed):
    rng=np.random.default_rng(seed)
    clock=perf_counter()
    mode=seed%2
    B=np.eye(n)*rng.uniform(.4,1.5)+rng.normal(size=(n,n))*.18
    Q=np.linalg.qr(rng.normal(size=(n,2*k)))[0]
    r=np.exp(rng.uniform(-.2,.2,k))
    theta=rng.uniform(1.74,2.32,k)
    if seed%4==0:
        B=np.roll(np.eye(n),1,axis=0)
        B[0,-1]=(-1)**(n+1)
        w,v=np.linalg.eig(B)
        ix=np.where((w.imag>1e-6)&(w.real<0))[0]
        if len(ix)>=k:
            ix=ix[np.argsort(w.real[ix])[:k]]
            Q=np.stack([u for i in ix for u in [v[:,i].real,v[:,i].imag]],axis=1)
            theta=np.angle(w[ix])
    x=np.r_[rng.normal(size=2*n)*.3,B.ravel(),Q.ravel(),np.c_[r,theta].ravel()]
    bounds=[(None,None)]*(len(x)-2*k)+[(.65,1.6),(1.58,2.92)]*k
    def obj(x,t,eps,details=False):
        u,v=x[:2*n].reshape(2,n)
        S,back=model(x[2*n:],n,k)
        C=S@S+np.outer(u,v)
        val,G,p=score(S,t,mode)
        val2,H,q=score(C,t,mode)
        if details:return S,C,p,q
        g=np.r_[H@v,H.T@u,back(G+H@S.T+S.T@H)]
        return val+val2+eps*(x@x),g+2*eps*x
    if seed in (2200,2201):
        u=rng.normal(size=len(x))
        val,g=obj(x,.01,.001)
        fd=(obj(x+1e-6*u,.01,.001)[0]-obj(x-1e-6*u,.01,.001)[0])/2e-6
        assert abs(fd-g@u)<1e-4*max(abs(fd),1)
    for t,eps in ((.05,2e-4),(.002,1e-7),(.00005,1e-10)):
        res=minimize(obj,x,args=(t,eps),bounds=bounds,method='L-BFGS-B',jac=True,
                     options=dict(maxiter=600,maxcor=28,ftol=1e-16,gtol=1e-11))
        x=res.x
        S,C,p,q=obj(x,t,eps,True)
        print(n,k,seed,t,res.nit,perf_counter()-clock,p,q,np.linalg.cond(S),*x[-2*k:],flush=True)
        if min(p,q)>1e-9:
            np.savetxt(f'correction-{n}-{k}-{seed}.txt',np.vstack([S,*x[:2*n].reshape(2,n)]))
            if min(fg(S,0.)[2],fg(C,0.)[2])>1e-10:
                return True
if __name__=='__main__':
    for seed in range(2200,2240):
        for n in range(3,11):
            for k in range(1,1+(1 if n<6 else 2)):
                if run(n,k,seed):quit()

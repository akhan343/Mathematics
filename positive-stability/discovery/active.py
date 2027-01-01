"""Cutting-plane heuristic for larger normal matrices. Matches complementary
minors via orthogonality. Exploration only, not a full minor check."""
from time import perf_counter
import numpy as np
from scipy.optimize import minimize
from math import pi
def canonical(S,n):
    S=set(S)
    T=set(range(n))-S
    if len(S)>len(T):S=T
    if not S:return ()
    return min(tuple(sorted(((i-j)*sg)%n for i in S)) for j in S for sg in [1,-1])
def run(n,seed):
    t=perf_counter()
    k=n//2
    rng=np.random.default_rng(seed)
    V=np.exp(2j*np.pi/n*np.outer(np.arange(n),np.arange(k)+(1-.5*(n%2==0))))
    T=(V.T[:,:,None]*V.T[:,None,:].conj())*2/n
    def matrices(x):
        u=np.exp(1j*x)
        P=T*u[:,None,None]
        C=P*u[:,None,None]
        return (np.stack((P.real.sum(axis=0),C.real.sum(axis=0)))+(n%2)/n,
                -np.stack((P.imag,2*C.imag)))
    patterns={tuple(range(ell)) for ell in range(1,k+1)}
    samples={canonical(np.where(rng.random(n)<rng.random())[0],n) for _ in range(300)}
    for m in range(1,min(6,k)):
        if np.gcd(m,n)==1:
            for ell in range(1,k+1):patterns.add(canonical((np.arange(ell)*m)%n,n))
    samples.discard(())
    def index(H):
        return [(np.array(v),v) for ell in range(1,k+1) if (v:=[u for u in sorted(H) if len(u)==ell])]
    def obj(x):
        A,G=matrices(x)
        R=np.zeros_like(A)
        val=0.
        for I,_ in groups:
            sub=A[:,I[:,:,None],I[:,None,:]]
            det=np.linalg.det(sub)
            # Bounded derivative for large negative violations
            y=np.minimum(0.,det-r)
            if (y<0).any():
                val+=np.sum(y*y)
                for l in [0,1]:
                    js=np.where(y[l]<0)[0]
                    if len(js):
                        J=I[js]
                        H=sub[l,js]
                        D=(y[l,js]*det[l,js])[:,None,None]*np.linalg.pinv(H).transpose(0,2,1)
                        np.add.at(R[l],(J[:,:,None],J[:,None,:]),D)
        return val*.5+eps*x@x,np.einsum('hij,hkij->k',R,G)+2*eps*x
    def find(H,A):
        vals=[]
        for I,v in index(H):
            sub=A[:,I[:,:,None],I[:,None,:]]
            ms=np.linalg.det(sub).min(axis=0)
            vals+=list(zip(ms.tolist(),v))
        return sorted(vals)
    x=np.r_[rng.uniform(1.95,2.3),rng.uniform(-.63,.63,k-1)]
    prev=set()
    for loop in range(12):
        groups=index(patterns)
        for r,eps in [(.002,2.e-6),(.00005,1.e-9)]:
            res=minimize(obj,x,jac=True,method='L-BFGS-B',bounds=[(1.7,2.85)]+[(-1.1,1.1)]*(k-1),
                  options=dict(maxiter=160,maxcor=18,ftol=1e-15,gtol=1e-10))
            x=res.x
        A,_=matrices(x)
        low=find(patterns,A)
        # expand the worst masks by one bit
        pool=set(samples)
        for _,I in low[:12]:
            if I in prev: continue
            prev.add(I)
            for i in range(n):pool.add(canonical(set(I)^{i},n))
        pool.discard(())
        worst=find(pool-patterns,A)
        add=[I for v,I in worst[:20] if v<r]
        print(n,seed,loop,perf_counter()-t,len(patterns),low[0],worst[:1],len(add),x.tolist(),flush=True)
        if not add: break
        patterns.update(add)
if __name__=="__main__":
    for n in [11,14,16,17,19,20,23,24,29,32,37,40]:
        for seed in range(80,84):run(n,seed)

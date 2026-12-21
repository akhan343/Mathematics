"""Heuristic sign and transpose orbit closure at the diagonal witness."""
from itertools import product
from collections import Counter
from pathlib import Path
import numpy as np, resource,time

def symout():
    start=time.perf_counter()
    folder=Path("build/alg-bridge")
    data=np.load(folder/"line.npz")
    d=data["D"]
    out=data["out"].reshape(17,-1,8,8)
    cost=data["cost"]
    norm=lambda x:np.max(abs(x),axis=(1,2))
    j=np.kron([[0,1],[-1,0]],np.eye(4))
    y=out[-1,cost[-1]>0]
    z=y.transpose(0,2,1)
    b=(d-z)@y@j
    y=y[(norm(z@j@y-j)<1e-6)&(norm(b+b.transpose(0,2,1))<1e-6)]
    print("found",len(y),"uncertified roots")
    signs=[]
    for i,k,l,h in product([1,-1],repeat=4):
        s=np.array([1,i,k,l,h,h*i,h*k,h*l],dtype=float)
        signs.append(s[:,None]*s[None,:])
    print("deterministic, binary64, NumPy",np.__version__)
    print("max norm",norm(y).max())
    for tol in [1e-3,1e-5,1e-7]:
        p=(np.arange(64)+1)/64+np.sin(1.32*np.arange(64))*1j
        score=np.stack([((q*s).reshape(-1,64)@p).real for q in [y,y.transpose(0,2,1)] for s in signs])
        best=np.max(score,axis=0)
        bestid=np.argmax(score,axis=0)
        order=best.argsort()
        pos=order[np.r_[True,np.diff(best[order])>tol]]
        a=y[pos]
        stabilizers=sum((norm(a-q*s)<tol).astype(int) for q in [a,a.transpose(0,2,1)] for s in signs)
        print("tol",tol,"projected orbits",len(a),"sizes",sorted(Counter(32//stabilizers).items()),
              "closure",np.sum(32//stabilizers))
        if tol==1e-5: np.save(folder/"reps.npy",a)
    w=out[-2,(cost[-2]>0)&(cost[-1]<=0)]
    w=w[norm(w)>1e2]
    print("large nonterminal",len(w))
    w=w/norm(w)[:,None,None]
    u=w.transpose(0,2,1)
    err=np.stack([norm(j@q-e*q) for q in [w,u] for e in [1j,-1j]])
    print("quantiles of all final directions",np.quantile(err.min(axis=0),[0,.25,.5,.75,1]))
    print("quantiles of singular values",np.quantile(np.linalg.svd(w,compute_uv=False),[.25,.5,.75],axis=0))
    print("wall seconds",time.perf_counter()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

if __name__=="__main__": symout()

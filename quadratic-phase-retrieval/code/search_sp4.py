"""Numerical probe of complex dimension eight using quaternionic skew matrices.

Regard a vector as X in H^4 modulo right multiplication by a complex
unit. X i X* is invariant and determines its orbit, including zero. A
difference has quaternionic rank at most two. Seek a real k-plane in
sp(4) avoiding that rank locus, giving 36-k measurements. The scores
are floating-point diagnostics, never proofs.
"""
import argparse
import numpy as np
from search_complex import orth, unit


def basis():
    # Complex realization of sp(4) with Frobenius norm one.
    I=np.eye(2,dtype=complex)
    i=1j*np.diag([1.,-1.])
    j=np.array([[0.,1.],[-1.,0.]])
    rows=[]
    for r in range(4):
        for s in range(r,4):
            for t in [I,i,j,i@j]:
                if r==s and t is I:
                    continue
                E=np.zeros((4,4))
                E[r,s]=1
                T=np.kron(E,t)
                T=T-T.T.conj()
                rows.append(T/np.linalg.norm(T))
    B=np.array(rows).reshape(36,64)
    assert np.allclose((B@B.T.conj()).real,np.eye(36))
    return B


B=basis()


def score(K,X,direct):
    M=(X@K@B).reshape(-1,8,8)
    if direct:
        # Eigenvalues in pairs +/- s_a. Keep the two largest pairs.
        w,U=np.linalg.eigh(1j*M)
        val=2*(w[:,-2:]**2).sum(1)
        w[:,2:6]=0
        G=(-1j*U*w[:,None,:])@U.transpose(0,2,1).conj()
    else:
        H=-M@M
        G=2*H@M
        val=2*(np.abs(H)**2).sum((1,2))
    grad=(G.reshape(-1,64)@B.T.conj()).real
    return val,grad


def attack(K,X,direct,reps):
    for _ in range(reps):
        v,g=score(K,X,direct)
        X=unit(X+1.55*(g@K.T-v[:,None]*X))
    return X


def run(o,seed):
    rng=np.random.default_rng(seed)
    K=orth(rng.normal(size=(o.dim,36)))
    X=unit(rng.normal(size=(108,o.dim)))
    g=np.zeros_like(K)
    best=np.inf
    for n in range(o.steps):
        X[:12]=unit(rng.normal(size=(12,o.dim)))
        X=attack(K,X,o.direct,3)
        v,G=score(K,X,o.direct)
        p=np.exp((v-v.max())/max(0.00008,0.01*(1-n/o.steps)**2))
        grad=(X.T*p)@G/p.sum()
        grad-=grad@K.T@K
        g=.8*g+.2*grad
        K=orth(K-(.15*(1-n/o.steps)**2+.0007)*g/np.linalg.norm(g))
        if (n+1)%200==0:
            Z=attack(K,unit(rng.normal(size=(192,o.dim))),o.direct,60)
            t=score(K,Z,o.direct)[0].max()
            if t < best:
                prev=K.copy()
                best=t
    Z=attack(prev,unit(rng.normal(size=(512,o.dim))),True,350)
    gap=1-score(prev,Z,True)[0].max()
    print(seed,"rank" if o.direct else "purity",o.dim,
          f"sample objective {best:.10g} minimum squared tail {gap:.4g}",flush=True)
    if gap>1e-7:
        np.save(f"sp4-{o.dim}-{seed}-{int(o.direct)}.npy",prev)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=1729)
    p.add_argument("--count",type=int,default=6)
    p.add_argument("--steps",type=int,default=1200)
    p.add_argument("--dim",type=int,default=12)
    p.add_argument("--direct",action="store_true")
    o=p.parse_args()
    if o.steps%200 or o.steps<1:
        p.error("--steps must be a positive multiple of 200")
    print(o,flush=True)
    for seed in range(o.seed,o.seed+o.count):
        run(o,seed)

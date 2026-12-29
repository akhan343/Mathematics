"""Search a structured family of eleven real measurements in dimension seven.

Write C^4 as real dimension eight and take the hyperplane Im z_0=0.
The complex symmetric tensor (xy^T+yx^T)/2 then has real (0,0) entry.
An eight-dimensional real kernel in that 19-space missing complex rank <=2
would suffice. A rank-two matrix of Frobenius norm one has purity >= 1/2.
We minimize a sampled upper envelope of the purity, or the sum of squares of
the top two singular values for a direct search. No floating-point output
from this program is used as proof.
"""
import argparse
import numpy as np


def basis():
    E = np.eye(16).reshape(-1,4,4)
    B = np.array([(E[4*i+j]+E[4*j+i])/np.sqrt(2*(1+(i==j)))
                  for i in range(4) for j in range(i,4)])
    return np.concatenate([B,1j*B[1:]]).reshape(19,16)


def unit(x):
    return x / np.linalg.norm(x,axis=1,keepdims=True)


def orth(U):
    Q,R = np.linalg.qr(U.T)
    return (Q*np.sign(np.diag(R))).T


BASIS = basis()


def score(K,X,direct):
    M = ((X@K)@BASIS).reshape(-1,4,4)
    if direct:
        U,w,V = np.linalg.svd(M)
        G = (U[:,:,:2]*w[:,None,:2]) @ V[:,:2,:]
        values = (w[:,:2]**2).sum(axis=1)
    else:
        H = M@M.transpose(0,2,1).conj()
        G = H@M
        values = (np.abs(H)**2).sum(axis=(1,2))
    grad = (G.reshape(-1,16)@BASIS.T.conj()).real
    return values, grad


def adversary(K,X,direct,n):
    for _ in range(n):
        values,G = score(K,X,direct)
        X = unit(X+1.7*(G@K.T-values[:,None]*X))
    return X


def run(seed,steps,direct,dim):
    rng=np.random.default_rng(seed)
    K=orth(rng.normal(size=(dim,19)))
    X=unit(rng.normal(size=(144,dim)))
    g=np.zeros_like(K)
    best=np.inf
    for it in range(steps):
        X[:16] = unit(rng.normal(size=(16,dim)))
        X = adversary(K,X,direct,3)
        val,G=score(K,X,direct)
        temp=max(0.00008,0.02*(1-it/steps)**3)
        p=np.exp((val-val.max())/temp)
        grad=(X.T*p)@G/p.sum()
        grad-=grad@K.T@K
        g=0.78*g+0.22*grad
        step=0.12*(1-it/steps)**2+0.001
        K=orth(K-step*g/np.linalg.norm(g))
        if (it+1)%200==0:
            Z=adversary(K,unit(rng.normal(size=(320,dim))),direct,100)
            t=score(K,Z,direct)[0].max()
            if t < best:
                prev=K.copy()
                best=t
    Z=unit(rng.normal(size=(1024,dim)))
    Z=adversary(prev,Z,True,250)
    d=score(prev,Z,True)[0].max()
    print(f"seed {seed} dim {dim} mode {'rank2' if direct else 'purity'} "
          f"best sampled objective {best:.12g}, probed squared distance to rank 2 {1-d:.4g}",flush=True)
    if 1-d>1e-8:
        np.save(f"kernel-{dim}-{seed}-{int(direct)}.npy",prev)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=33)
    p.add_argument("--count",type=int,default=5)
    p.add_argument("--steps",type=int,default=1200)
    p.add_argument("--dim",type=int,default=8)
    o=p.parse_args()
    if o.steps%200 or o.steps<1:
        p.error("--steps must be a positive multiple of 200")
    for seed in range(o.seed,o.seed+o.count):
        for direct in (False,True):
            run(seed,o.steps,direct,o.dim)


"""Constrained max-min optimization over two real matrix powers.
Use analytic cofactor derivatives, even at singular trial submatrices."""
from time import perf_counter
import numpy as np
from scipy.optimize import minimize
from itertools import combinations
from search import plane
from similarity import allmin

def constraints(n,X):
    # Smooth two equality conditions for a unit eigenvalue, via the complex
    # determinant. All real entries are free, with a fixed spectral angle.
    return np.array([[j in S for j in range(n)] for k in range(1,n+1)
                     for S in combinations(range(n),k)])

def cofactor(M):
    n=M.shape[-1]
    I=np.array([[j for j in range(n) if i!=j] for i in range(n)])
    return (-1.)**np.add.outer(np.arange(n),np.arange(n))*np.linalg.det(
        M[...,I[:,None,:,None],I[None,:,None,:]])

def run(n,seed):
    start=perf_counter()
    masks=constraints(n,None)
    rng=np.random.default_rng(seed)
    eye=np.eye(n)
    theta=rng.uniform(.51+.51/n,.99-1./n)*np.pi
    z=np.exp(1j*theta)
    phases=np.arange(n)*np.pi/n+.17*rng.normal(size=n)
    base=np.roll(eye,1,axis=1) if seed%2 else eye
    if seed%2 and n%2==0:base[-1]*=-1
    A=plane(np.r_[(base+.23*rng.normal(size=(n,n))).ravel(),phases,z.real,z.imag],n)[0]
    def eq(x):
        d=np.linalg.det(x[:-1].reshape(n,n)-z*eye)
        return np.array([d.real,d.imag])
    def eq_jac(x):
        g=cofactor(x[:-1].reshape(n,n)-z*eye).ravel()
        return np.array([np.r_[g.real,0],np.r_[g.imag,0]])
    def data(M):
        return np.where(masks[:,:,None],M,eye)
    def pos(x):
        M=x[:-1].reshape(n,n)
        return np.r_[np.linalg.det(data(M)),np.linalg.det(data(M@M))]-x[-1]
    def jac(x):
        M=x[:-1].reshape(n,n)
        U=cofactor(data(M))*masks[:,:,None]
        V=cofactor(data(M@M))*masks[:,:,None]
        return np.c_[np.vstack((U,M.T@V+V@M.T)).reshape(-1,n*n),-np.ones(2*len(masks))]
    x=np.r_[A.ravel(),min(allmin(A))]
    if seed==700:
        v=rng.normal(size=x.size)
        for f,j in ((eq,eq_jac),(pos,jac)):
            np.testing.assert_allclose(j(x)@v,(f(x+v*1.e-6)-f(x-v*1.e-6))/2.e-6,atol=1e-6,rtol=2e-5)
    ans=minimize(lambda x:-x[-1],x,method='SLSQP',jac=lambda x:np.r_[np.zeros(n*n),-1.],
        constraints=[dict(type='eq',fun=eq,jac=eq_jac),dict(type='ineq',fun=pos,jac=jac)],
        bounds=[(-2.,2.)]*(n*n)+[(None,1.)],options=dict(ftol=1.e-10,maxiter=180))
    M=ans.x[:-1].reshape(n,n)
    p,q=allmin(M).reshape(2,-1).min(axis=1)
    u=np.linalg.eigvals(M).real.min()
    print(n,seed,perf_counter()-start,theta,ans.nit,ans.status,ans.x[-1],p,q,
          np.linalg.norm(eq(ans.x)),u,np.linalg.cond(M),flush=True)
    if p>1.e-10 and q>1.e-10 and u<0:
        np.savetxt(f'constrained-{n}-{seed}.txt',M)
        return True
if __name__=='__main__':
    for seed in range(700,740):
        for n in (5,6):
            if run(n,seed):quit()

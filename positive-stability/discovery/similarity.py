"""Prescribed spectra. Real row replacements, including a linear program
that optimizes each row of the similarity basis for both powers at once.
"""
from itertools import combinations
from time import perf_counter
import numpy as np
from scipy.optimize import minimize,linprog
import search

def spectrum(n,j):
    J=np.eye(n)
    J[0:2,0:2]=[[-.5,-np.sqrt(.75)],[np.sqrt(.75),-.5]]
    if j<3:
        J[2,2]=.75
        J[3,3]=[.75,.75,.94][j]
        if j==1: J[2,3]=.5
    elif j==3:
        J[:2,:2]=[[-180,-24*np.sqrt(154)],[24*np.sqrt(154),-180]]
        J[:2,:2]/=348
        J[2,2]=19/12
        J[3,3]=16/12
    elif j==4:
        J[0,0]=J[1,1]=-.65
        J[0,1]=-np.sqrt(1-.65**2)
        J[1,0]=-J[0,1]
        J[2,2]=J[3,3]=np.sqrt(.5)
        J[3,2]=-J[2,2]
        J[2,3]=J[2,2]
    else:
        J[2:,2:]=np.diag(np.geomspace(.08,12,n-2))
    return J

def rows(A):
    n=len(A)
    yield np.ones((1,n),dtype=bool)
    for k in range(1,n):
        ci=np.array(list(combinations(range(n),k)))
        masks=np.zeros((len(ci),n),dtype=bool)
        masks[np.arange(len(ci))[:,None],ci]=True
        yield masks

def allmin(A):
    n=len(A)
    masks=np.concatenate(list(rows(A)))
    ids=np.eye(n)
    return np.concatenate([np.linalg.det(np.where(masks[:,:,None],M,ids)) for M in (A,A@A)])

def sweep(A,rng):
    # (I+e_i u^T) A (I-e_i u^T), u_i=0. Only one changed row
    # in the determinant of [S J on I, S off I] divided by det S.
    n=len(A)
    for i in rng.permutation(n):
        m=allmin(A)
        E=np.eye(n)
        D=np.delete(E,i,axis=0)
        cols=[]
        for v in D:
            H=np.outer(E[i],v)
            cols.append(allmin((E+H)@A@(E-H))-m)
        r=linprog(np.r_[np.zeros(n-1),-1],A_ub=np.c_[-np.array(cols).T,np.ones(len(m))],
                  b_ub=m,bounds=[(-.25,.25)]*(n-1)+[(None,None)],method="highs",
                  options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if r.success and r.x[-1]>min(m)+1e-8:
            H=np.outer(E[i],r.x[:-1]@D)
            A=(E+H)@A@(E-H)
    return A

def run(n,j,seed):
    start=perf_counter()
    rng=np.random.default_rng(seed)
    J=spectrum(n,j)
    x0=(np.linalg.qr(rng.normal(size=(n,n)))[0]@np.diag(np.geomspace(1,1+seed%5,n))
        @np.linalg.qr(rng.normal(size=(n,n)))[0]).ravel()
    def obj(x):
        S=x.reshape(n,n)
        R=np.linalg.inv(S)
        A=S@J@R
        f,d,w=search.fg(A,r)
        g,h,v=search.fg(A@A,r)
        G=d+h@A.T+A.T@h+2*eps*A
        return f+g+eps*(A*A).sum(),(G@R.T@J.T-A.T@G@R.T).ravel()
    for r,eps in [(.05,1e-4),(.001,1e-8)]:
        res=minimize(obj,x0,method="L-BFGS-B",jac=True,
            options=dict(maxiter=700,maxcor=20,ftol=1e-15,gtol=1e-10))
        x0=res.x
    S=x0.reshape(n,n)
    A=S@J@np.linalg.inv(S)
    pre=min(allmin(A))
    if n<=7:A=sweep(A,rng)
    post=min(allmin(A))
    print(n,j,seed,perf_counter()-start,np.linalg.cond(S),res.nit,pre,post,flush=True)
    if post>1e-9:
        np.savetxt(f"similar-{n}-{j}-{seed}.txt",A)
        return True
if __name__=="__main__":
    for n in range(4,10):
        for j in range(6):
            for seed in range(61,75):
                if run(n,j,seed):quit()

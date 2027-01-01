import numpy as np
import search
from scipy.optimize import minimize
from time import perf_counter

def run(n,k,rng):
    I=np.eye(n)
    def obj(x):
        A=x.reshape(n,n)
        H=np.linalg.inv(I+A)
        S=2*I-4*H+4*H@H
        M=S[:k,:k]
        v=np.linalg.det(M)
        d=max(.02+v,0)
        F=np.zeros_like(A)
        if d>0:
            F[:k,:k]=d*v*np.linalg.inv(M.T)
        G=4*H.T@(F-H.T@F-F@H.T)@H.T
        y,g,w=search.fg(A,.02)
        z,h,u=search.fg(A@A,.02)
        return y+z+.5*d*d+1e-9*x@x,(G+g+A.T@h+h@A.T).ravel()+2e-9*x
    x=rng.normal(size=(n,n))+I*rng.uniform(.2,2.)
    ans=minimize(obj,x.ravel(),method='L-BFGS-B',jac=True,options=dict(ftol=1e-16,maxiter=500,gtol=1e-10))
    A=ans.x.reshape(n,n)
    v=min(search.fg(B,.0)[2] for B in [A,A@A])
    H=np.linalg.inv(I+A)
    w=np.linalg.det((2*I-4*H+4*H@H)[:k,:k])
    print(n,k,v,w,ans.nit,flush=True)
    if v>1e-8 and w< -1e-8:
        print(repr(A))
        return True
rng=np.random.default_rng(2091)
for i in range(100):
    for n in range(3,9):
        for k in range(1,n):
            if run(n,k,rng):quit()

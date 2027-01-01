"""Relative gain array diagonal. Tightness tests, not a stability certificate."""
import numpy as np
import search
from scipy.optimize import minimize
from time import perf_counter

def run(n,k,seed):
    rng=np.random.default_rng(seed)
    I=np.eye(n)
    def obj(x,eps):
        A=x.reshape(n,n)
        H=np.linalg.inv(A)
        m=np.diag(A)[:k]*np.diag(H)[:k]
        w=np.sqrt(np.maximum(m,0)+eps)
        v=w.mean()
        d=(m>0)*1./(2*k*w)
        F=np.zeros_like(A)
        J=F.copy()
        i=np.arange(k)
        F[i,i]=d*H[i,i]
        J[i,i]=d*A[i,i]
        G=F-H.T@J@H.T
        y,g,_=search.fg(A,eps)
        z,h,_=search.fg(A@A,eps)
        return y+z+eps*v+1e-6*eps*x@x,(eps*G+g+A.T@h+h@A.T).ravel()+2e-6*eps*x
    x=rng.normal(size=(n,n))+I*rng.uniform(.2,2.)
    best=1e5
    for eps in [.05,.002,.00005,1.e-7]:
        ans=minimize(obj,x.ravel(),args=(eps,),jac=True,method='L-BFGS-B',options=dict(ftol=1e-17,maxiter=350,gtol=1e-13))
        x=ans.x
        A=x.reshape(n,n)
        if min(search.fg(B,.0)[2] for B in [A,A@A])>1.e-10:
            w=np.sqrt(np.diag(A)*np.diag(np.linalg.inv(A)))
            v=w[:k].mean()
            if v<best:best=v;res=A
    return best, res if best<1e4 else None
if __name__=='__main__':
    start=perf_counter()
    for n in range(3,10):
        for k in [1,n-1,n]:
            v=min(((*run(n,k,i),i) for i in range(31,46)),key=lambda t:t[0])
            print(n,k,v[0],v[2],perf_counter()-start,flush=True)

"""Search directly in the entries, enforcing instability of every deletion.
Orders five and six. No imposed eigenvectors. Last Hurwitz minors computed
from principal-minor sums. Independent numerical detection at endpoints."""
from basins import lib
from search import fg
from similarity import allmin
import numpy as np
from time import perf_counter
from scipy.optimize import minimize

def deletion(n):
    inc=np.zeros((n,n,1<<n))
    for j in range(n):
        for i in range(1<<n):
            if i&(1<<j)==0:inc[j,i.bit_count(),i]=1
    # Normalize a negative last nontrivial Hurwitz determinant by the sum
    # of the unsigned monomials. Sufficient for instability via one deletion.
    def calc(m,tol):
        u=inc@m
        if n==5:
            _,a,b,c,d=u.T
            L=a*b*c
            R=c*c+a*a*d
            dL=np.stack((a*0,b*c,a*c,a*b,a*0)).T
            dR=np.stack((a*0,2*a*d,a*0,2*c,a*a)).T
        else:
            _,a,b,c,d,e=u.T
            # abc d -a^2 d^2 - c^2 d + 2ade + bce -ab^2 e - e^2
            L=a*b*c*d+2*a*d*e+b*c*e
            R=a*a*d*d+c*c*d+a*b*b*e+e*e
            dL=np.stack((a*0,b*c*d+2*d*e,a*c*d+c*e,a*b*d+b*e,a*b*c+2*a*e,2*a*d+b*c)).T
            dR=np.stack((a*0,2*a*d*d+b*b*e,2*a*b*e,2*c*d,2*a*a*d+c*c,a*b*b+2*e)).T
        scale=np.abs(L)+np.abs(R)+1.e-12
        z=(L-R)/scale
        dz=((dL-dR)-z[:,None]*(np.sign(L)[:,None]*dL+np.sign(R)[:,None]*dR))/scale[:,None]
        w=np.maximum(z+tol,0)
        return w@w/2,np.einsum('i,ij,ijk->k',w,dz,inc),z
    return calc

def loss(A,calc,r,eps,weight):
    n=len(A)
    m=np.zeros(1<<n)
    lib.calc_all(n,A,m)
    D=np.zeros_like(A)
    a,b,z=calc(m,r)
    h=np.minimum(m-r,0)
    f=h@h/2+a*weight
    lib.reverse_all(n,A,m,h+weight*b,D)
    g,d,v=fg(A@A,r)
    return f+g+eps*np.sum(A*A),D+A.T@d+d@A.T+2*eps*A,z

def run(n,seed):
    rng=np.random.default_rng(seed)
    start=perf_counter()
    calc=deletion(n)
    T=np.roll(np.eye(n),1,axis=1)
    if n%2==0:T[-1]*=-1
    if seed%3==0:
        A=.3*np.eye(n)+1.1*T
    elif seed%3==1:
        A=np.eye(n)
        A[:3,:3]=.25*np.eye(3)+np.roll(np.eye(3),1,axis=0)
    else:
        A=rng.normal(size=(n,n))
        A=np.eye(n)+np.triu(A,1)
    x=(A+rng.normal(size=(n,n))*rng.choice([.05,.2,.55])).ravel()
    def f(x):
        val,g,z=loss(x.reshape(n,n),calc,r,eps,w)
        return val,g.ravel()
    for stage,(r,eps,w) in enumerate([(.06,1.e-3,.12),(.015,1.e-5,1),(.0005,1.e-8,1)]):
        opt=minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=700,maxcor=30,ftol=1e-16,gtol=1.e-11))
        x=opt.x
        A=x.reshape(n,n)
        ms=allmin(A).reshape(2,-1).min(axis=1)
        eig=np.linalg.eigvals(A).real.min()
        z=loss(A,calc,r,eps,w)[2]
        print(n,seed,stage,perf_counter()-start,opt.nit,*ms,eig,z.min(),z.max(),np.linalg.cond(A),flush=True)
        if min(ms)>1.e-9 and eig<0:
            np.savetxt(f'deletion-{n}-{seed}.txt',A)
            return True
if __name__=='__main__':
    for n in (5,6):
        for seed in range(400,600):
            if run(n,seed):quit()

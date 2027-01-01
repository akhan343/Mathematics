"""Two or more bad pairs in a Cayley pencil, with freely moving right eigenvectors."""
import numpy as np
from scipy.optimize import minimize
from time import perf_counter
import cayley

def model(x,n,k):
    B=x[:n*n].reshape(n,n)
    Q=x[n*n:-2*k].reshape(n,2*k)
    J=np.zeros((2*k,2*k))
    for j,(r,t) in enumerate(x[-2*k:].reshape(-1,2)):
        a,b=r*np.cos(t),r*np.sin(t)
        J[2*j:2*j+2,2*j:2*j+2]=[[a,b],[-b,a]]
    U=np.linalg.inv(Q.T@Q)
    R=U@Q.T
    E=Q@J-B@Q
    X=B+E@R
    def back(G):
        H=G@R.T
        dB=G-H@Q.T
        dQ=H@J.T-X.T@H+dB.T@E@U
        dJ=Q.T@H
        dq=[]
        for j,(r,t) in enumerate(x[-2*k:].reshape(-1,2)):
            D=dJ[2*j:2*j+2,2*j:2*j+2]
            a,b=np.trace(D),D[0,1]-D[1,0]
            dq.extend([a*np.cos(t)+b*np.sin(t),r*(-a*np.sin(t)+b*np.cos(t))])
        return np.r_[dB.ravel(),dQ.ravel(),dq]
    return X,back

def calc(x,n,k,r,eps,full=False):
    X,pull=model(x,n,k)
    I=np.eye(n)
    R=np.linalg.inv(I+X@X)
    Y=2*X@R
    val,d,u=cayley.signed(X,r)
    val2,h,v=cayley.signed(Y,r)
    if full:return X,Y,u,v
    pen=eps*((Y*Y).sum()+(X*X).sum())
    H=(h+2*eps*Y)@R.T
    D=Y.T@H
    G=d+2*eps*X+2*H-X.T@D-D@X.T
    return val+val2+pen,pull(G)

def run(n,k,seed):
    t0=perf_counter()
    rng=np.random.default_rng(seed)
    B=rng.normal(size=(n,n))*.3
    Q=np.linalg.qr(rng.normal(size=(n,2*k)))[0]
    if seed%3==0:
        B=np.zeros_like(B)
    if seed%3==1:
        t=np.arange(n)*np.pi/n
        Q=np.array([w for j in range(k) for w in (np.cos((2*j+1)*t),np.sin((2*j+1)*t))]).T
        B=np.triu(np.ones((n,n)),1)
        B=(B-B.T)*rng.uniform(.1,.85)
    x=np.r_[B.ravel(),Q.ravel(),np.c_[rng.uniform(1.1,2.7,k),rng.uniform(1.,2.,k)].ravel()]
    bd=[(None,None)]*(n*n+n*2*k)+[(1.05,6.),(.35,2.79)]*k
    if seed==1100:
        u=rng.normal(size=x.shape)
        f,g=calc(x,n,k,.08,.01)
        dt=1e-6
        slope=(calc(x+dt*u,n,k,.08,.01)[0]-calc(x-dt*u,n,k,.08,.01)[0])/(2*dt)
        assert abs(slope-g@u)<3e-5*max(1,abs(slope))
    for r,e in ((.2,.01),(.02,1e-5),(.0001,1.e-10)):
        ans=minimize(calc,x,args=(n,k,r,e),jac=True,bounds=bd,method='L-BFGS-B',
              options=dict(maxiter=700,ftol=1.e-16,gtol=1.e-11,maxcor=35))
        x=ans.x
        X,Y,u,v=calc(x,n,k,r,e,True)
        I=np.eye(n)
        A=np.linalg.solve(I-X,I+X)
        print(n,k,seed,perf_counter()-t0,r,ans.nit,u,v,np.linalg.cond(A),np.sum(np.linalg.eigvals(A).real<0),*x[-2*k:],flush=True)
        if min(u,v)>1.e-8:
            np.savetxt(f'pairs-{n}-{k}-{seed}.txt',A,fmt='%.17g')
            return True
if __name__=='__main__':
    for seed in range(1100,1140):
        for n in (7,8,9,10,11,12):
            if run(n,2,seed):quit()

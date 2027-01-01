"""Realifications with two prescribed complex eigenvectors."""
import numpy as np
from search import fg
from scipy.optimize import minimize
from time import perf_counter

def model(x,m):
    entries=x.view(np.complex128)
    B=entries[:m*m].reshape(m,m)
    Q=entries[m*m:-2].reshape(m,2)
    J=np.diag(entries[-2:])
    U=np.linalg.inv(Q.conj().T@Q)
    R=U@Q.conj().T
    E=Q@J-B@Q
    C=B+E@R
    A=np.block([[C.real,-C.imag],[C.imag,C.real]])
    def back(G):
        H=G[:m,:m]+G[m:,m:]+1j*(G[m:,:m]-G[:m,m:])
        F=H@R.conj().T
        dB=H-F@Q.conj().T
        dQ=F@J.conj().T-C.conj().T@F+dB.conj().T@E@U
        dJ=np.diag(Q.conj().T@F)
        return np.r_[dB.ravel(),dQ.ravel(),dJ].view(float)
    return A,back

def obj(x,m,r,eps):
    A,pull=model(x,m)
    v,G,u=fg(A,r)
    w,H,y=fg(A@A,r)
    return v+w+eps*(A*A).sum(),pull(G+A.T@H+H@A.T+2*eps*A)

def run(m,seed):
    t0=perf_counter()
    rng=np.random.default_rng(seed)
    B=np.eye(m,dtype=complex)+rng.normal(size=(m,m,2)).view(complex).reshape(m,m)*.25
    Q=np.linalg.qr(rng.normal(size=(m,2,2)).view(complex).reshape(m,2))[0]
    if seed%3==0:
        P=np.roll(np.eye(m,dtype=complex),1,axis=1)
        P[-1,0]=1j
        C,V=np.linalg.eig(P)
        B=P+.1*rng.normal(size=(m,m))
        Q=V[:,C.real.argsort()[:2]]
    x=np.r_[B.ravel(),Q.ravel(),-.5+.87j,-.5-.87j].view(float)
    bd=[(None,None)]*(len(x)-4)+[(-1.5,-.15),(.35,1.45),(-1.5,-.15),(-1.45,-.35)]
    if seed==800:
        v=rng.normal(size=x.shape)
        val,g=obj(x,m,.1,.01)
        dt=1e-6
        slope=(obj(x+dt*v,m,.1,.01)[0]-obj(x-dt*v,m,.1,.01)[0])/(2*dt)
        assert abs(slope-g@v)<3e-5*max(abs(slope),1)
    for r,e in ((.05,1.e-4),(.002,1.e-7),(.00005,1.e-11)):
        ans=minimize(obj,x,args=(m,r,e),jac=True,bounds=bd,method='L-BFGS-B',
              options=dict(maxiter=420,ftol=1.e-16,gtol=1.e-11,maxcor=35))
        x=ans.x
        A,_=model(x,m)
        u,v=[fg(B,0)[2] for B in (A,A@A)]
        print(2*m,seed,perf_counter()-t0,r,ans.nit,u,v,np.linalg.cond(A),*x[-4:],flush=True)
        if min(u,v)>1.e-8:
            np.savetxt(f'complex-{m}-{seed}.txt',A)
            return True
if __name__=='__main__':
    for seed in range(800,835):
        for m in (4,5,6,7):
            if run(m,seed):quit()

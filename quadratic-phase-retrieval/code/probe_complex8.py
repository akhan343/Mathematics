import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
import argparse

def basis(d):
    i,j=np.triu_indices(d,1)
    v=np.zeros((len(i),d,d))
    v[np.arange(len(i)),i,j]=1/np.sqrt(2)
    v[np.arange(len(i)),j,i]=-1/np.sqrt(2)
    return v.reshape(len(i),-1)

class Problem:
    def __init__(self,d,m,real=False):
        self.d,self.m,self.real=d,m,real
        self.V=basis(d)
        self.n=len(self.V)

    def curvature(self,X):
        B=self.V.T@X
        C=B@B.T.conj()
        return C.reshape((self.d,)*4).transpose(1,3,2,0).reshape(C.shape)
    def adjoint(self,P):
        C=P.reshape((self.d,)*4).transpose(3,0,2,1).reshape(P.shape)
        return self.V@C@self.V.T
    def obj(self,x,tau,gamma):
        X=x.reshape(self.n,-1) if self.real else x.reshape(-1,2).view(np.complex128).reshape(self.n,-1)
        tr=np.vdot(X,X).real
        t,e=np.linalg.eigh(self.curvature(X)/tr)
        tw=t[self.m:]
        ew=e[:,self.m:]
        f=logsumexp(-tw/tau)
        w=np.exp(-tw/tau-f)
        J=self.adjoint((ew*w)@ew.T.conj())
        g=(2/tr)*((w@tw)*X-J@X)
        if gamma==0:
            return tau*f,g.ravel().view(np.float64)
        d=self.d
        B=(self.V.T@X).reshape(d,-1)
        R=(B@B.T.conj()/tr)-np.eye(d)/d
        l=np.vdot(R,R).real
        g+=4*gamma/tr*(self.V@(R@B).reshape(d*d,-1)-l*X)
        return tau*f+gamma*l,g.ravel().view(np.float64)

    def search(self,X,steps=100,gm=1.0):
        x=X.ravel().view(np.float64)
        for tau in [0.01,0.003,0.0006,0.0001,0.00002,0.000003]:
            opt=minimize(self.obj,x,args=(tau,gm),jac=True,method='L-BFGS-B',
                        options=dict(maxiter=steps,maxls=30,ftol=1e-14,gtol=1e-10))
            x=opt.x/np.linalg.norm(opt.x)
        return x.reshape(X.shape) if self.real else x.view(np.complex128).reshape(X.shape)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--d',type=int,default=8)
    p.add_argument('--m',type=int,default=24)
    p.add_argument('--seed',type=int,default=3271)
    p.add_argument('--steps',type=int,default=120)
    p.add_argument('--rounds',type=int,default=12)
    p.add_argument('--out')
    p.add_argument('--real',action='store_true')
    p.add_argument('--plain',action='store_true')
    args=p.parse_args()
    prob=Problem(args.d,args.m,args.real)
    rng=np.random.default_rng(args.seed)
    best=-np.inf
    print(args)
    for i in range(args.rounds):
        rank=[2,3,4,5,6,7,8,10,12,15,20,prob.n][i%12]
        X=rng.normal(size=(prob.n,rank))
        if not args.real:
            X=X+1j*rng.normal(size=X.shape)
        gm=0.0 if args.plain else [0.3,3.,30.,0.03][(i//12)%4]
        X=prob.search(X,args.steps,gm)
        t=np.linalg.eigvalsh(prob.curvature(X))
        print(i,rank,t[args.m],t[args.m-2:args.m+2],flush=True)
        if t[args.m]>best:
            best=t[args.m]
            print('best',np.round(t,7),flush=True)
            if args.out: np.save(args.out,X)
    print('best',best)
if __name__=='__main__': main()


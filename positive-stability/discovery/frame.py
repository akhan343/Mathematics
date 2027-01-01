"""A scalar complement with two arbitrary or repeated unstable pairs."""
import numpy as np
from time import perf_counter
from scipy.optimize import minimize
from cayley import signed

def setup(n,seed):
    rng=np.random.default_rng(seed)
    U=np.linalg.qr(rng.normal(size=(n,4)))[0]
    if seed%4==0:
        # Two nontrivial eigenspaces of three-cycles at the P0 boundary
        U=np.kron(np.eye(2),np.array([[1,0],[-.5,.75**.5],[-.5,-.75**.5]]))
        U=np.pad(U,((0,n-6),(0,0)))+.04*rng.normal(size=(n,4))
    if seed%4==1:
        u=2*np.pi*np.arange(n)/n
        U=np.array([np.cos(u),np.sin(u),np.cos(2*u),np.sin(2*u)]).T
    T=U.T+rng.normal(size=(4,n))*.1
    return np.r_[U.ravel(),T.ravel(),np.tile([rng.uniform(-.5,.5),np.pi*2/3],2)]

def obj(x,n,mode,t,eps,details=False):
    U=x[:4*n].reshape(n,4)
    T=x[4*n:8*n].reshape(4,n)
    R=np.linalg.inv(T@U)
    V=R@T
    z=np.exp(x[-4::2]+1j*x[-3::2])
    if mode==0:z[:]=np.exp(-.22+2j*np.pi/3)
    if mode==1:z[1]=z[0]
    val=0.
    gu=np.zeros_like(U)
    gv=np.zeros_like(V)
    dz=np.zeros(2,complex)
    scores=[]
    for j in (1,2):
        y=z**j
        k=(y-1)/(y+1)
        J=np.zeros((4,4))
        for i,r in enumerate(k):
            J[2*i:2*i+2,2*i:2*i+2]=[[r.real,-r.imag],[r.imag,r.real]]
        M=U@J@V
        v,G,s=signed(M,t)
        scores.append(s)
        val+=v
        gu+=G@V.T@J.T
        gv+=J.T@U.T@G
        H=U.T@G@V.T
        dk=(np.diag(H).reshape(2,2).sum(axis=1)+1j*(np.diag(H,1)[::2]-np.diag(H,-1)[::2]))
        dz+=dk*(2*j*y/(1+y)**2)
    if details:return np.eye(n)+U@np.block([[block(z[0]),np.zeros((2,2))],[np.zeros((2,2)),block(z[1])]])@V,scores,z,np.linalg.cond(T@U)
    if mode==0:dz[:]=0
    if mode==1:dz[0]+=dz[1];dz[1]=0
    val+=eps*((U*U).sum()+(V*V).sum()+(T*T).sum())
    gv+=2*eps*V
    gt=R.T@gv@(np.eye(n)-U@V).T+2*eps*T
    gu+=2*eps*U-V.T@gv@V.T
    return val,np.r_[gu.ravel(),gt.ravel(),np.c_[dz.real,-dz.imag].ravel()]

def block(z):return np.array([[z.real-1,-z.imag],[z.imag,z.real-1]])

def run(n,seed):
    start=perf_counter()
    x=setup(n,seed)
    mode=seed%3
    if seed<3303:
        u=np.random.default_rng(seed).normal(size=x.shape)
        val,g=obj(x,n,mode,.05,.01)
        fd=(obj(x+1e-6*u,n,mode,.05,.01)[0]-obj(x-1e-6*u,n,mode,.05,.01)[0])/2e-6
        assert abs(fd-g@u)<1e-4*max(1,abs(fd))
    bounds=[(None,None)]*(8*n)+[(-1.9,1.9),(1.61,2.8)]*2
    for t,eps in ((.05,1e-3),(.002,1e-6),(.00005,1e-10)):
        res=minimize(obj,x,args=(n,mode,t,eps),bounds=bounds,jac=True,method='L-BFGS-B',
                     options={'maxiter':520,'maxcor':30,'ftol':1e-16,'gtol':1e-11})
        x=res.x
        A,(a,b),z,c=obj(x,n,mode,t,eps,True)
        print(n,seed,mode,perf_counter()-start,t,res.nit,a,b,c,np.linalg.cond(A),*z,flush=True)
        if min(a,b)>1e-9:
            np.savetxt(f'frame-{n}-{seed}.txt',A,fmt='%.17g')
            return True

if __name__=='__main__':
    for seed in range(3300,3324):
        for n in (7,8,9,10,11,12,13):
            if run(n,seed):quit()

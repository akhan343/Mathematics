from search import *
def experiment(n,seed):
    rng=np.random.default_rng(seed)
    t=time.perf_counter()
    x=np.r_[(np.eye(n)+rng.normal(size=(n,n))*rng.uniform(.1,1.4)).ravel(),rng.normal(size=n)*2]
    def obj(x):
        A=x[:n*n].reshape(n,n)
        T=np.exp(x[-n:])
        M=T[:,None]*A
        f,d,w=fg(A,r)
        g,h,v=fg(A@A,r)
        G=d+h@A.T+A.T@h+2*eps*A
        # objective on ratios of positive coefficients. For quartics
        # H3 = a b c - c² - a² d. Cubics take d=0.
        a=M.trace()
        I=np.eye(n)
        B=M@M
        b=(a*a-B.trace())*.5
        c=(a**3-3*a*B.trace()+2*(M@B).trace())/6
        e=np.linalg.det(M) if n==4 else 0.
        if min(a,b,c)<1e-11 or e<0:
            return f+g+eps*(A*A).sum()+0.6,np.r_[G.ravel(),np.zeros(n)]
        J=a*b*c
        K=c*c+a*a*e
        R=(J-K)/(J+K)+.01
        if R>0:
            da=I
            db=I*a-M.T
            dc=I*b-a*M.T+B.T
            de=e*np.linalg.inv(M).T
            dJ=b*c*da+a*c*db+a*b*dc
            dK=2*c*dc+2*a*e*da+a*a*de
            H=R*2*(K*dJ-J*dK)/(J+K)**2
            return f+g+eps*(A*A).sum()+R**2*.5,np.r_[(G+T[:,None]*H).ravel(),(M*H).sum(axis=1)]
        return f+g+eps*(A*A).sum(),np.r_[G.ravel(),np.zeros(n)]
    for r,eps in [(.1,1e-4),(.01,1e-6),(.001,1e-8)]:
        res=minimize(obj,x,jac=True,method='L-BFGS-B',bounds=[(None,None)]*(n*n)+[(-6,6)]*n,options=dict(maxiter=600,maxcor=20,ftol=1e-15,gtol=1e-10))
        x=res.x
        A=x[:n*n].reshape(n,n)
        T=np.exp(x[-n:])
        w,v=[fg(M,r)[2] for M in (A,A@A)]
        val=np.linalg.eigvals(T[:,None]*A).real.min()
        print(n,seed,time.perf_counter()-t,res.nit,w,v,val,flush=True)
        if min(w,v)>0 and val<0:
            print(A,T,flush=True)
            np.savetxt(f'scaling-{n}.txt',np.vstack((A,T)))
            return True
if __name__=='__main__':
    for n in (3,4):
        for seed in range(250):
            if experiment(n,seed):break

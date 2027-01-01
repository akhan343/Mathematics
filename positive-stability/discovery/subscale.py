from search import *
def work(n,seed):
 rng=np.random.default_rng(seed)
 start=time.perf_counter()
 for trial in range(100):
  x=(np.eye(n)+rng.normal(size=(n,n))*rng.uniform(.2,.7))
  x[:3,:3]=np.eye(3)*.5+np.roll(np.eye(3),1,axis=0)*1.3
  def fun(x):
   A=x[:n*n].reshape(n,n)
   y,d,_=fg(A,r)
   z,g,_=fg(A@A,r)
   T=np.exp(x[-3:]);T=T*3/T.sum()
   B=T[:,None]*A[:3,:3]
   a=B.trace();b=(a*a-np.trace(B@B))/2;c=np.linalg.det(B)
   v=max(0.,a*b-c+r);G=d+A.T@g+g@A.T
   H=v*((b+a*a)*np.eye(3)-a*B.T-c*np.linalg.inv(B).T)
   G[:3,:3]+=T[:,None]*H
   return y+z+.5*v*v+e*(A*A).sum(),np.r_[G.ravel()+2*e*A.ravel(),(B*H).sum(axis=1)-T/3*(B*H).sum()]
  x=np.r_[x.ravel(),rng.normal(size=3)]
  for r,e in [(.05,.0001),(.005,1e-7),(.0005,1e-9)]:
   res=minimize(fun,x,jac=True,method='L-BFGS-B',options=dict(maxiter=800,ftol=1e-16,gtol=1e-9))
   x=res.x
   A=x[:n*n].reshape(n,n)
   T=np.exp(x[-3:])
   q,p=fg(A,.01)[2],fg(A@A,.01)[2]
   v=np.linalg.eigvals(T[:,None]*A[:3,:3]).real.min()
   print(n,trial,time.perf_counter()-start,r,res.nit,p,q,v,flush=True)
   if q>1e-7 and p>1e-7 and v<0:
    print(repr(A),T,flush=True)
    np.savetxt('subscale-'+str(n)+'.txt',np.vstack((A,np.r_[T,np.zeros(n-3)])))
    return True
if __name__=='__main__':work(4,31)

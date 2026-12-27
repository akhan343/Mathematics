from problem import *
from scipy.linalg import qr
from scipy.optimize import least_squares
import time
m=int(sys.argv[1]);d=int(sys.argv[2]);seed=int(sys.argv[3])
trials=int(sys.argv[4])
rng=np.random.default_rng(seed)
cs=[Problem(*v) for v in map(json.loads,open(f'charts{m}.jsonl')) if v[0][-1]==d]
sel=[int(line.split()[0]) for line in open(f'dims{d}') if int(line.split()[-1])>=int(sys.argv[5])]
method=int(sys.argv[5]) if len(sys.argv)>6 else 0
t0=time.time()
for it in range(trials):
 for i in rng.permutation(sel):
    p=cs[i]
    X=rng.uniform(-1,1,p.n)*rng.uniform(.5,1.5)
    f,J,_=p.calc(X)
    cols=qr(J,mode='economic',pivoting=True)[2][:p.rows]
    free=np.setdiff1d(np.arange(p.n),cols)
    if method==1:
      cols=np.sort(rng.choice(p.n,size=p.rows,replace=False))
    if method==2:
      scale=np.linalg.norm(J,axis=1)
    else: scale=np.ones(p.rows)
    cache=[]
    def ev(w):
      if not cache or not np.array_equal(X[cols],w):
        X[cols]=w
        y,J,h=p.calc(X)
        cache[:]=[y/scale,J[:,cols]/scale[:,None]]
      return cache
    R=least_squares(lambda w:ev(w)[0],X[cols],jac=lambda w:ev(w)[1],method="lm",xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=340)
    X[cols]=R.x
    f,J,h=p.calc(X)
    s=np.linalg.svd(J,compute_uv=False)
    if it%10==0: print("trial",it,"chart",i,"size",p.n,p.rows,"norm",max(abs(X)),"err",max(abs(f)),"sigma",s[-1],"time",round(time.time()-t0,2),flush=True)
    if max(abs(f))<1.e-7 and s[-1]>1e-8:
       pivot=qr(J,mode='economic',pivoting=True)[2][:p.rows]
       dlt=np.linalg.norm(np.linalg.solve(J[:,pivot],f))
       if dlt>1e-6:continue
       print("found",i,it,p.ds,p.ops,max(abs(f)),s[-1],s[0],max(abs(X)),dlt,flush=True)
       json.dump(dict(ds=p.ds,ops=p.ops,z=X.tolist(),weights=h.tolist(),cols=pivot.tolist()),open(f"solution{d}-{i}-{it}.json","w"))
       sys.exit(0)

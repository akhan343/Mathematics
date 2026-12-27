import ctypes as ct
import sys
import numpy as np
import json
from scipy.optimize import least_squares
from pathlib import Path
from time import time
lib=ct.CDLL(str(Path(__file__).resolve().with_name("libduppoly.dylib")))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
lib.run.argtypes=[arr,arr,arr,ct.c_int]
lib.run.restype=None
rows=[3]+list(range(5,43))
n=len(rows)
def calc(z,mode):
    y=np.zeros(n);J=np.zeros((n,n))
    lib.run(z,y,J,mode)
    return y,J
def seek(seed,trials,cases):
 rng=np.random.default_rng(seed);start=time()
 for it in range(trials):
  for k,s in [cases[j] for j in rng.permutation(len(cases))]:
    path=Path(f"poly-{k}-{s}.json")
    if path.exists(): continue
    X=rng.uniform(-1,1,n)*rng.uniform(.3,1.2)
    mode=it%2
    X[23]=abs(X[23])
    target=np.zeros(n)
    if k==43:
        from math import comb
        target=np.array([(-1)**(44-i)*(comb(44,i)-44*comb(43,i))/32**(44-i) for i in rows])
    elif s:target[rows.index(k)]=s
    cache=[]
    def ev(v):
      if not cache or not np.array_equal(X,v):
        X[:]=v
        y,J=calc(X,mode)
        cache[:]=[y-target,J]
      return cache
    R=least_squares(lambda v:ev(v)[0],X.copy(),jac=lambda v:ev(v)[1],method="lm",xtol=1e-13,ftol=1e-13,gtol=1e-13,max_nfev=320)
    X=R.x.copy()
    if mode:X[23]=X[23]**2
    if X[23]<1e-8:continue
    y,J=calc(X,0);f=y-target
    if not np.all(np.isfinite(f)):continue
    sv=np.linalg.svd(J,compute_uv=False)
    if it%10==0:print(it,k,s,max(abs(X)),max(abs(f)),sv[-1],round(time()-start,2),flush=True)
    if max(abs(f))<1.e-7 and sv[-1]>1e-9:
       dlt=np.linalg.norm(np.linalg.solve(J,f))
       if dlt>1e-6:continue
       print("found",k,s,it,max(abs(f)),sv[-1],sv[0],max(abs(X)),dlt,flush=True)
       json.dump(dict(k=k,s=s,z=X.tolist()),path.open("w"))
  if all(Path(f"poly-{k}-{s}.json").exists() for k,s in cases):break
if __name__=="__main__":
 cases=[(k,s) for k in ([int(v) for v in sys.argv[3:]] or rows) for s in ([1] if k%2 else [1,-1])]
 seek(int(sys.argv[1]),int(sys.argv[2]),cases)

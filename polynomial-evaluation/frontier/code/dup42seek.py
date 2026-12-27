import ctypes as ct
import sys
import numpy as np
import json
from scipy.optimize import least_squares
from pathlib import Path
from time import time
lib=ct.CDLL(str(Path(__file__).resolve().with_name("libdup42.dylib")))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
lib.run.argtypes=[arr,arr,arr,ct.c_int]
lib.run.restype=None
rows=[3]+list(range(5,42))
n=len(rows)
def calc(z,mode):
    y=np.zeros(n);J=np.zeros((n,n+2))
    lib.run(z,y,J,mode)
    return y,J

from scipy.linalg import qr
def seek(seed,trials):
 rng=np.random.default_rng(seed);start=time()
 for it in range(trials):
    X=rng.uniform(-1,1,n+2)*rng.uniform(.3,1.2)
    mode=it%2
    X[24]=abs(X[24])
    f,J=calc(X,mode)
    cols=qr(J,pivoting=True,mode='economic')[2][:n]
    if it%5==3:
        cols=np.setdiff1d(np.arange(n+2),[0,8])
    if it%5==2:
        cols=np.setdiff1d(np.arange(n+2),[5,8])
    cache=[]
    def ev(v):
      if not cache or not np.array_equal(X[cols],v):
        X[cols]=v
        y,J=calc(X,mode)
        cache[:]=[y,J[:,cols]]
      return cache
    R=least_squares(lambda v:ev(v)[0],X[cols],jac=lambda v:ev(v)[1],method="lm",xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=350)
    X[cols]=R.x
    if mode:X[24]=X[24]**2
    y,J=calc(X,0);f=y
    if not np.all(np.isfinite(f)):continue
    sv=np.linalg.svd(J,compute_uv=False)
    if it%50==0:print(it,max(abs(X)),max(abs(f)),sv[-1],X[24],round(time()-start,2),flush=True)
    if max(abs(f))<1.e-7 and sv[-1]>1e-9:
       cols=qr(J,pivoting=True,mode='economic')[2][:n]
       dlt=np.linalg.norm(np.linalg.solve(J[:,cols],f))
       if dlt>1e-6:continue
       print("found",it,max(abs(f)),sv[-1],sv[0],max(abs(X)),dlt,X[24],flush=True)
       if X[24]<1e-9:continue
       json.dump(dict(z=X.tolist(),cols=cols.tolist()),open(f"correct42solution{it}.json","w"))
       return
if __name__=="__main__":
 seek(int(sys.argv[1]),int(sys.argv[2]))

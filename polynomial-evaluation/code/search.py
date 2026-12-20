"""Floating point search for regular sparse targets. See verify.py for proof checks."""
import ctypes as ct
import json
from pathlib import Path
import sys
from math import comb
import numpy as np
from scipy.optimize import least_squares

DLL=ct.CDLL(str(Path(sys.argv[1]).resolve()))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
DLL.run.argtypes=[ct.c_int,arr,arr,arr]
DLL.run.restype=None
def calc(t,z):
    y,J=np.empty(27), np.empty((27,27))
    DLL.run(t,z,y,J)
    return y,J

def fit(t,x,k,s,n):
    tgt=np.zeros(27)
    if k==31:
        tgt[:]=[comb(32,i)*(-1/32)**(32-i)+comb(31,i)*(-1/32)**(31-i) for i in [3,*range(5,31)]]
    else:
        tgt[0 if k==3 else k-4]=s
    def fun(v): return calc(t,v)[0]-tgt
    def jac(v): return calc(t,v)[1]
    r=least_squares(fun,x,jac,method='lm',max_nfev=n,ftol=1.e-13,xtol=1.e-13,gtol=1.e-13)
    if np.max(np.abs(r.fun))<1.e-7:
        sv=np.linalg.svd(r.jac,compute_uv=False)
        if sv[-1]>1.e-9 and np.max(np.abs(r.x)) < 1.e4 and np.linalg.norm(np.linalg.solve(r.jac,r.fun))<1.e-6:
            return r.x, np.log10(sv[0]/sv[-1])

if __name__=='__main__':
    out=Path(sys.argv[2])
    rng=np.random.default_rng(int(sys.argv[3]))
    tasks=[(k,s) for k in [3,*range(5,31)] for s in ([1,-1] if k%2==0 else [1])]
    if len(sys.argv)>5: tasks=[(31,1)]
    for i in range(int(sys.argv[4])):
        rng.shuffle(tasks)
        for k,s in tasks:
            path=out/f'{k}_{s}.json'
            if path.exists(): continue
            shape=int(rng.integers(3))
            x=rng.normal(size=27)*rng.uniform(.3,1.2)
            a=fit(shape,x,k,s,300)
            if a:
                sol,cond=a
                print(i,k,s,shape,round(cond,2),flush=True)
                path.write_text(json.dumps([k,s,shape,sol.tolist()]))
        if not i%20: print('round',i,flush=True)
        if all((out/f'{k}_{s}.json').exists() for k,s in tasks): break

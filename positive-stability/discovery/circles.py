import numpy as np
from scipy.optimize import differential_evolution, minimize
from time import perf_counter
from itertools import combinations

def reps(n):
    for k in range(1,n):
        for I in combinations(range(n),k):
            if all(I<=tuple(sorted((sg*j+x)%n for j in I)) for sg in [1,-1] for x in range(n)):
                yield I

def search(n,seed=31):
    start=perf_counter()
    masks=[np.array(x) for x in reps(n)]
    ind=np.arange(n)
    def get(z):
        spec=np.r_[1.,z[0]+1j*z[1],z[2:n-1-(n+1)%2:2]+1j*z[3:n-1:2],([z[-1]] if n%2==0 else [])]
        M=np.fft.irfft(spec,n=n)[ind[:,None]-ind]
        return M
    args=[np.array([x for x in masks if len(x)==k]) for k in range(1,n)]
    def fun(z):
        M=get(z)
        ms=[np.linalg.det(A[i[:,:,None],i[:,None,:]]) for A in (M,M@M) for i in args]
        return -min(np.concatenate(ms))
    box=[(-1.5,-.17),(.2,2)]+[(.05,2),(-1.3,1.3)]*((n-3)//2)+([(.05,2)] if n%2==0 else [])
    r=differential_evolution(fun,box,seed=seed,popsize=8,maxiter=250,tol=1e-8)
    print(n,seed,perf_counter()-start,r.fun,r.x,get(r.x)[0],flush=True)
if __name__=="__main__":
    for n in range(4,12): search(n)

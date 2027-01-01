"""Seek a positive relation by linear programming on orbit columns."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
import sys
from time import perf_counter

def search(path):
    start=perf_counter()
    print(path,flush=True)
    data=[]
    ptr=[0]
    names=[]
    for line in open(path):
        name,*pairs=line.split()
        v=[int(x) for x in name.strip(',').split(',')]
        if 65 in v and path.endswith("only"):continue
        names.append(v)
        data.extend([tuple(map(int,y.split(':'))) for y in pairs])
        ptr.append(len(data))
    T=np.asarray(data)
    del data
    X=csc_matrix((T[:,1].astype(float),T[:,0],ptr))
    print(X.shape,X.nnz,flush=True)
    s=np.arange(len(names))
    for k in range(100):
        keep=(((X>0).sum(1).A1>0)&((X<0).sum(1).A1>0))
        mask=(X[~keep].getnnz(0)==0)
        X=X[keep][:,mask];s=s[mask]
        print(k,X.shape,X.nnz,flush=True)
        if not X.shape[1] or mask.all():break
    if not X.shape[1]:return
    r=linprog(np.zeros(X.shape[0]),A_ub=-X.T,b_ub=-np.ones(X.shape[1]),bounds=(None,None),method='highs')
    print(r.status,r.message,perf_counter()-start,flush=True)
    if not r.success:
        Y=X.tolil()
        Y.resize((X.shape[0]+1,X.shape[1]))
        Y[-1,:]=np.array([[int(64 not in names[i] and 65 not in names[i]) for i in s]])
        p=linprog(np.ones(len(s)),A_eq=Y.tocsc(),b_eq=np.r_[np.zeros(X.shape[0]),1.])
        print(p.status,p.message,flush=True)
        if p.success:
            print([(names[i],f) for i,f in zip(s,p.x) if f>1.e-10],flush=True)
if __name__=='__main__':
    for col in sys.argv[1:]:
        search(col)

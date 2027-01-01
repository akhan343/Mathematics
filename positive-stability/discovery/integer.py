"""Simplify by SLSQP, followed by integer coordinate descent."""
import numpy as np
from scipy.optimize import minimize
from itertools import combinations
from time import perf_counter
rng=np.random.default_rng(31031)
n=4
sets=np.array([[k in x for k in range(n)] for j in range(1,n+1) for x in combinations(range(n),j)])
def principal(A):
    return np.concatenate([np.linalg.det(np.where(sets[:,:,None],M,np.eye(n))) for M in (A,A@A)])
def cost(x):
    M=x.reshape(n,n)
    if np.linalg.det(M)<=1e-12: return 10.
    B=np.linalg.inv(M)[:3,:3]
    if np.linalg.det(B)<=1e-15: return 10.
    pr=np.diag(B)*np.diag(np.linalg.inv(B))
    return np.sqrt(np.abs(pr)).sum()
def desc():
    A=np.loadtxt('scaling-4.txt')[:4]
    A=A[[0,1,3,2]][:,[0,1,3,2]]
    for _ in range(20):
        t=np.linalg.norm(A,axis=0)**.25/np.linalg.norm(A,axis=1)**.25
        A=A*t[:,None]/t
    A=A/np.max(abs(A))
    start=perf_counter()
    for e in [.01,.005,.002,.001,.0005,.0001,.00001]:
        res=minimize(cost,A.ravel(),method='SLSQP',bounds=[(-1.,1.)]*16,
            constraints=[dict(type='ineq',fun=lambda x:principal(x.reshape(n,n))-e)],
            options=dict(ftol=1.e-10,maxiter=500))
        print(perf_counter()-start,e,res.fun,res.success,min(principal(res.x.reshape(n,n))),flush=True)
        if res.success and res.fun<1.:
            A=res.x.reshape(n,n)
            print(A,flush=True)
            if res.fun<.99:yield A.copy()

def test(pool):
    ok=pool
    for pow_ in range(1,3):
        for j in range(1,5):
            I=np.array(list(combinations(range(n),j)))
            mats=ok if pow_==1 else ok@ok
            mask=(np.linalg.det(mats[:,I[:,:,None],I[:,None,:]])>.5).all(1)
            ok=ok[mask]
            if len(ok)==0:return
    M=np.linalg.inv(ok)[:,:3,:3]
    score=np.sqrt(np.diagonal(M,axis1=1,axis2=2)*np.diagonal(np.linalg.inv(M),axis1=1,axis2=2)).sum(1)
    i=score.argmin()
    if score[i]<1:return ok[i],score[i]

if __name__=='__main__':
    start=perf_counter()
    A0=list(desc())
    for k in range(2,101):
        for A in A0:
            pool=np.floor(k*A+rng.uniform(-.35,1.35,size=(5000,n,n)))
            res=test(pool)
            if res:
                print(perf_counter()-start,k,res,flush=True)
                np.savetxt('smallD.txt',res[0],fmt='%d')
                exit()

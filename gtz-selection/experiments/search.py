"""Exploratory Grassmann chart search. Values below one require exact follow-up."""
import argparse
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import qr

def search(n, r, seed, weighted):
    rng = np.random.default_rng(seed)
    sets = np.array(list(combinations(range(n), r)))
    mask = np.eye(n)[sets].sum(axis=1)
    Q = np.linalg.qr(rng.standard_normal((n,r)))[0]
    p = qr(Q.T, pivoting=True)[2]
    X = np.linalg.solve(Q[p[:r]].T, Q[p[r:]].T).T
    d = X.size
    def unpack(z):
        A = np.vstack([np.eye(r), z[:d].reshape(n-r,r)])
        w = z[d:d+n] if weighted else np.full(n,1/n)
        return A,w
    def objective(z):
        A,w = unpack(z)
        L = np.linalg.inv(np.linalg.cholesky(A.T@(w[:,None]*A)))
        B = (A@L.T)[sets]
        eig,vec = np.linalg.eigh(B.transpose(0,2,1)@B)
        val = eig[:,0]
        v = vec[:,:,0]@L
        f = v@A.T
        grad = ((mask - val[:,None]*w)*f)[:,r:,None] * (2*v[:,None,:])
        jac = grad.reshape(len(val),d)
        if weighted:
            jac = np.hstack([jac,-val[:,None]*f**2])
        return val, jac
    z = np.r_[X.ravel(), np.full(n,1/n) if weighted else []]
    bounds = [(-8,8)]*d + ([(1.e-4,1)]*n if weighted else []) + [(0,100)]
    constraints = [dict(type='ineq', fun=lambda z:z[-1]-objective(z)[0],
                        jac=lambda z:np.column_stack([-objective(z)[1],np.ones(len(sets))]))]
    if weighted:
        constraints.append(dict(type='eq',fun=lambda z:z[d:-1].sum()-1,
                                jac=lambda z:np.r_[np.zeros(d),np.ones(n),0]))
    opt = minimize(lambda z:z[-1],np.r_[z,max(objective(z)[0])],method='SLSQP',
                   jac=lambda z:np.r_[np.zeros(len(z)-1),1],constraints=constraints,bounds=bounds,
                   options=dict(maxiter=220,ftol=2e-12))
    A,w = unpack(opt.x)
    w = w/w.sum()
    H = np.linalg.qr(A*np.sqrt(w[:,None]))[0]/np.sqrt(w[:,None])
    vals = np.linalg.svd(H[sets],compute_uv=False)[:,-1]**2
    C = A/np.linalg.norm(A,axis=1)[:,None]
    twins = (np.abs(C@C.T)>1-1.e-8).sum()-n
    return max(vals), (max(vals)-vals<1.e-7).sum(), twins//2, opt.success, A, w

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--starts',type=int,default=24)
    args = parser.parse_args()
    for n,r,wt in [(8,3,False),(8,4,False),(9,3,False),(9,4,False),(6,3,True),
                   (10,5,False),(12,3,False),(8,4,True),(10,4,True)]:
        results = []
        for seed in range(args.starts):
            val,active,twins,ok,A,w = search(n,r,seed,wt)
            results.append((val,seed,active,twins,ok))
            if val < 1 - 1.e-7:
                np.savez(f'candidate-{n}-{r}-{wt}-{seed}.npz',A=A,w=w)
        val,seed,active,twins,ok = min(results)
        print(f'n={n} r={r} weighted={wt} starts={args.starts} success={sum(t[-1] for t in results)} '
              f'min={val:.12g} median={np.median([t[0] for t in results]):.8g} '
              f'near_one={sum(abs(t[0]-1)<1.e-7 for t in results)} '
              f'best_seed={seed} active={active} parallel_pairs={twins}',flush=True)
if __name__ == '__main__':
    main()

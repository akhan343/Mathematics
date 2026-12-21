"""Fit the limiting matrices at zero on a 32-dimensional linear slice.

Inputs are the unverified end points of inward.py. Neither clustering nor
small residuals certify roots or supply bounds on their number.
"""
import platform
import resource
from time import perf_counter
import numpy as np
import scipy
from scipy.spatial import cKDTree

J = np.kron(np.array([[0.,1.],[-1.,0.]]),np.eye(4))
I = np.eye(8)


def sharp(x):
    return -J @ x.swapaxes(-1,-2) @ J


def rot(x):
    return -J @ x @ J


def even(x):
    return x + rot(x)


def linear(x, u):
    p = sharp(x) @ u - sharp(u) @ x
    q = u @ sharp(x) - x @ sharp(u)
    return np.concatenate((even(p),even(q)),axis=-2)


def kernel(u):
    c = linear(np.eye(64).reshape(64,8,8),u).reshape(64,128).T
    _,s,vh = np.linalg.svd(c, full_matrices=False)
    assert s[31] > 1.e-5 and s[32] < 1.e-10
    return vh[32:].conj().reshape(32,8,8)


def quadratic(x):
    a = sharp(x)
    m = a @ rot(x)
    return np.concatenate((a @ x - I, m - sharp(m)),axis=-2)


def refine(x, H, cap):
    alive = np.arange(len(x))
    basis = H.reshape(32,64)
    y = (x.reshape(-1,64) @ basis.conj().T @ basis).reshape(-1,8,8)
    steps = np.full(len(x), -1, dtype=int)
    h = H[None]
    ht = sharp(h)
    hr = rot(h)
    for k in range(cap+1):
        a = y[alive]
        res = quadratic(a).reshape(-1,128)
        small = np.max(abs(res),axis=1)<1.e-9
        steps[alive[small]] = k
        alive = alive[~small]
        if not len(alive) or k==cap:
            break
        w = a[~small,None]
        g = sharp(w) @ h + ht @ w
        m = sharp(w) @ hr + ht @ rot(w)
        jac = np.concatenate((g,m-sharp(m)),axis=-2).reshape(-1,32,128)
        # Batched Householder factorization, Hermitian metric only for
        # the numerical least squares step on the polynomial equations.
        q,r = np.linalg.qr(jac.swapaxes(1,2), mode='reduced')
        rhs = q.conj().swapaxes(1,2) @ res[~small,:,None]
        delta = np.linalg.solve(r,rhs)[...,0]
        y[alive] -= (delta @ H.reshape(32,64)).reshape(-1,8,8)
    return y, steps


def cluster(a, tol):
    # Project to four complex entries, sort into +/- pairs.
    v = a.reshape(len(a),64)[:,:4].copy().view(float)
    pairs = cKDTree(v).query_pairs(tol)
    keep = np.ones(len(a),bool)
    for i,j in pairs:
        if np.max(abs(a[i]-a[j])) < tol:
            keep[max(i,j)] = False
    return a[keep]


def histogram(a):
    t = np.trace(sharp(a) @ rot(a),axis1=1,axis2=2)
    return [int(sum(abs(t-j)<1.e-6)) for j in (-8,-4,0,4,8)]


def main(n=None):
    start = perf_counter()
    data = np.load('build/inward.npz')
    u = data['U'].reshape(8,8)
    output = data['out'][:,:n]
    status = data['cost'][:,:n]
    H = kernel(u)
    print('Python',platform.python_version(),'NumPy',np.__version__,'SciPy',scipy.__version__)
    print('complex128 deterministic, no certificates, levels -8,-4,0,4,8', flush=True)
    pts = []
    last = (status>0).sum(axis=0)
    ids = np.flatnonzero(last>=6)
    z = -rot(output[last[ids]-1,ids].reshape(-1,8,8))
    # Rapidly diverging trajectories do not supply bounded initials.
    a = z[np.max(abs(z),axis=(1,2))<300]
    print("last step >= 6",len(z),"cut at 300",len(a),flush=True)
    for w in np.array_split(a,1+len(a)//96):
        y,k = refine(w,H,10)
        good = (k>=0) & (np.max(abs(linear(y,u)),axis=(1,2))<1.e-9)
        pts.extend(y[good])
    print("refined",len(pts),histogram(np.array(pts)),flush=True)
    for tol in (1.e-6,1.e-8):
        p = cluster(np.array(pts),tol)
        v = cluster(np.concatenate([p,-p]),tol)
        print("distance",tol,"clusters",len(p),histogram(p),"with negatives",len(v),histogram(v),flush=True)
    np.savez('build/limit-newton.npz', U=u,y=v,direct=len(p))
    print("seconds",perf_counter()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else None)

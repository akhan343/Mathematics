"""Search for a strict biquadratic sum-of-squares certificate by curvature inertia.

Usage e.g. python3 code/search_sos.py --d 7 --m 11 --rounds 20
Run with VECLIB_MAXIMUM_THREADS=1 for small matrices.
"""
import argparse
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp


def bases(d):
    eye = np.eye(d * d).reshape(d, d, d, d)
    i, j = np.triu_indices(d, 1)
    k = np.arange(d)
    sym = np.concatenate((eye[k,k], (eye[i,j] + eye[j,i]) / np.sqrt(2)))
    skew = (eye[i,j] - eye[j,i]) / np.sqrt(2)
    return sym, skew


class Problem:
    def __init__(self, d, m):
        sym, skew = bases(d)
        self.d, self.m = d, m
        self.s, self.a = len(sym), len(skew)
        self.sym = sym.reshape(self.s, -1)
        self.skew = skew.reshape(self.a, -1)
        self.k = self.s - self.m

    def swap(self, mat):
        return mat.reshape((self.d,)*4).transpose(0,2,1,3).reshape(mat.shape)

    def curvature(self, B):
        return self.sym @ self.swap(self.skew.T @ B @ self.skew) @ self.sym.T

    def adjoint(self, P):
        return self.skew @ self.swap(self.sym.T @ P @ self.sym) @ self.skew.T

    def value(self, X):
        X = X.reshape(self.a, -1)
        return np.linalg.eigvalsh(self.curvature(X @ X.T)/np.sum(X*X))

    def obj(self, X, tau):
        X = X.reshape(self.a, -1)
        trace = np.sum(X*X)
        t, e = np.linalg.eigh(self.curvature(X @ X.T) / trace)
        tw = t[self.m:]
        ew = e[:, self.m:]
        f = logsumexp(-tw/tau)
        w = np.exp(-tw/tau-f)
        J = self.adjoint((ew*w) @ ew.T)
        g = (2/trace) * ((w @ tw) * X - J @ X)
        return tau*f, g.ravel()

    def search(self, X, steps=250):
        x = X.ravel()
        for tau in (0.01,0.003,0.0006,0.0001,2e-5):
            opt = minimize(self.obj, x, args=(tau,), method="L-BFGS-B",
                           jac=True, options={'maxiter': steps, 'maxls': 30,
                                              'ftol': 1e-13, 'gtol': 1e-10})
            x = opt.x / np.linalg.norm(opt.x)
        return x.reshape(X.shape)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--d", type=int, default=7)
    p.add_argument("--m", type=int, default=11)
    p.add_argument("--rounds", type=int, default=20)
    p.add_argument("--steps", type=int, default=250)
    p.add_argument("--seed", type=int, default=62618)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    prob = Problem(args.d, args.m)
    rng = np.random.default_rng(args.seed)
    best = -np.inf
    print("d m seed rounds steps", args.d, args.m, args.seed, args.rounds, args.steps)
    for i in range(args.rounds):
        rank = [2, 3, 4, 5, 6, 8, 12, prob.a][i % 8]
        X = prob.search(rng.standard_normal((prob.a,rank)),args.steps)
        t = prob.value(X)
        print(i,"rank",rank,"target",format(t[args.m],".9g"),"neighbors",
              np.array2string(t[args.m-2:args.m+3],precision=6),flush=True)
        if t[args.m] > best:
            best = t[args.m]
            print("best spectrum",np.array2string(t,precision=6),flush=True)
            if args.out:
                np.save(args.out, X)
    print("best",best)


if __name__ == "__main__":
    main()

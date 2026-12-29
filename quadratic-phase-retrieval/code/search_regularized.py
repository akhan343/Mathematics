"""Vary the spectral loss and penalize a non-scalar sum of H_i H_i^T.

All numerical eigenvalues here serve as discovery heuristics.
"""
from argparse import ArgumentParser

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

from search_sos import Problem


class Regularized(Problem):

    def __init__(self, d, m):
        super().__init__(d, m)
        self.u = self.sym @ np.eye(d).ravel() / np.sqrt(d)

    def obj(self, X, tau, reg=0, kind='hinge', sigma=0.002):
        X = X.reshape(self.a, -1)
        tr = np.sum(X * X)
        T = self.curvature(X @ X.T / tr)
        u = self.u
        t, e = np.linalg.eigh(T)
        tw = t[self.m:]
        ew = e[:, self.m:]
        r = T @ u - u / self.d
        freg = reg * (r @ r)
        greg = reg * (np.outer(r, u) + np.outer(u, r))
        if kind == 'lse':
            f = logsumexp(-tw / tau)
            w = -np.exp(-tw / tau - f)
            f *= tau
        elif kind == 'hinge':
            diff = np.minimum(tw - tau, 0)
            f = diff @ diff / 2
            w = diff
        elif kind == 'slope':
            diff = tw - tau
            w = -np.exp(-np.logaddexp(diff / sigma, 0))
            f = sigma * np.logaddexp(-diff / sigma, 0).sum()
        elif kind == 'arctan':
            diff = (tw - tau) / sigma
            f = -sigma * np.arctan(diff).sum()
            w = -1 / (1 + diff ** 2)
        Z = greg + ew * w @ ew.T
        J = self.adjoint(Z)
        g = 2 / tr * (J @ X - (Z * T).sum() * X)
        return (f + freg, g.ravel())

    def loop(self, rng, rank, kind, reg, nstep=220):
        x = rng.standard_normal((self.a, rank))
        vals = []
        best = -1
        cand = None
        for tau in [0.012, 0.006, 0.003, 0.001, 0.0003]:
            opt = minimize(self.obj, x.ravel(), args=(tau, reg, kind, tau / 3), method='L-BFGS-B', jac=True, options={'maxiter': nstep, 'ftol': 1e-14, 'gtol': 1e-10})
            x = opt.x.reshape(self.a, rank) / np.linalg.norm(opt.x)
            t = self.value(x)
            vals.append(t[self.m])
            if vals[-1] > best:
                best = vals[-1]
                cand = x.copy()
            if best > 1e-06:
                break
        return (best, cand, vals)

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--d", type=int, default=7)
    parser.add_argument("--m", type=int, default=11)
    parser.add_argument("--rounds", type=int, default=420)
    parser.add_argument("--seed", type=int, default=597818)
    args = parser.parse_args()
    p = Regularized(args.d, args.m)
    rng = np.random.default_rng(args.seed)
    print(args)
    best = -np.inf
    for i in range(args.rounds):
        rank = rng.choice([4, 5, 6, 7, 8, 10, 12, 15, 21])
        kind = rng.choice(["lse", "hinge", "slope", "arctan"])
        reg = 10**rng.uniform(-2, 1)
        if kind != "hinge":
            reg *= 100
        if rng.random() < .15:
            reg = 0
        b, x, values = p.loop(rng, rank, kind, reg)
        print(i, rank, kind, format(reg, ".5g"),
              " ".join(format(e, ".6g") for e in values), flush=True)
        if b > best:
            best = b
            print("BEST", best, p.value(x), flush=True)
            if best > 1e-7:
                break


if __name__ == "__main__":
    main()

"""Diagnostic searches on eleven-dimensional subspaces of symmetric 7 by 7 matrices.

The optimization modes use alternating-group symmetry, averaged conditioning,
and motion of approximate zero curves. Every score uses finite samples.
A large score alone cannot certify injectivity or a universal lower bound.
"""
import argparse
import itertools

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize
from scipy.special import logsumexp, ndtri
from scipy.stats import qmc

from search_sos import bases

def group_irreps():
    """Real representations of A5 in dimensions three, four and five."""
    N = null_space(np.ones((1, 5)))
    Gr = []
    for p in itertools.permutations(range(5)):
        X = np.eye(5)[list(p)]
        if np.linalg.det(X) > 0:
            Gr.append(N.T @ X @ N)
    R4 = np.array(Gr)
    E = np.eye(16).reshape((4,) * 4)
    H = np.array([E[0, 1] - E[1, 0] + E[2, 3] - E[3, 2], E[0, 2] - E[2, 0] + E[3, 1] - E[1, 3], E[0, 3] - E[3, 0] + E[1, 2] - E[2, 1]]) * 0.5
    R3 = (R4[:, None] @ H @ R4[:, None].transpose(0, 1, 3, 2)).reshape(60, 3, 16) @ H.reshape(3, 16).T
    R3 = R3.transpose(0, 2, 1)
    H5 = null_space(np.eye(3).reshape(1, 9) @ bases(3)[0].reshape(6, 9).T).T @ bases(3)[0].reshape(6, 9)
    R5 = (R3[:, None] @ H5.reshape(5, 3, 3) @ R3[:, None].transpose(0, 1, 3, 2)).reshape(60, 5, 9) @ H5.T
    R5 = R5.transpose(0, 2, 1)
    return (R3, R4, R5)

def intertwiner(B, X, Y):
    """Average a random bilinear map to obtain an intertwiner."""
    rng = np.random.default_rng(1)
    M = rng.standard_normal((B.shape[1], X.shape[1], Y.shape[1]))
    Z = np.einsum('kij,jlm,kal,kbm->iab', B, M, X, Y, optimize=True)
    if X is Y:
        Z = (Z + Z.transpose(0, 2, 1)) / 2
    Z *= np.sqrt(B.shape[1]) / np.linalg.norm(Z)
    return Z

def terms():
    """A two-parameter family with input 3 + 4 and output 1 + 1 + 4 + 5."""
    R, S, T = group_irreps()
    A = intertwiner(S, S, S)
    B = intertwiner(S, R, S)
    C = intertwiner(T, R, R)
    D = intertwiner(T, S, S)
    E = intertwiner(T, R, S)
    z = np.zeros((3, 11, 7, 7))
    z[0, 0, :3, :3] = np.eye(3) / np.sqrt(3)
    z[0, 1, 3:, 3:] = np.eye(4) * 0.5
    z[0, 2:6, 3:, 3:] = A
    z[0, 2:6, :3, 3:] = B
    z[0, 2:6, 3:, :3] = B.transpose(0, 2, 1)
    z[0, 6:, :3, :3] = C
    z[1, 6:, 3:, 3:] = D
    z[2, 6:, :3, 3:] = E
    z[2, 6:, 3:, :3] = E.transpose(0, 2, 1)
    return z

def normalize(X):
    return X / np.linalg.norm(X, axis=-1, keepdims=True)

def probe(B, rng, starts=24, steps=24):
    """Gauss–Newton search on pairs of unit spheres. Returns residuals, with early exit."""
    d = B.shape[1]
    m = len(B)
    X = normalize(rng.standard_normal((starts, d)))
    Y = normalize(rng.standard_normal((starts, d)))
    L = B.transpose(1, 0, 2).reshape(d, -1)
    for i in range(steps + 1):
        Jx = (Y @ L).reshape(-1, m, d)
        Jy = (X @ L).reshape(-1, m, d)
        v = Jx @ X[:, :, None]
        f = (v * v).sum(axis=(1, 2))
        if i == steps or (i % 5 == 4 and f.min() < 1e-19):
            return (np.sqrt(f), X, Y)
        Jx -= v * X[:, None, :]
        Jy -= v * Y[:, None, :]
        A = Jx @ Jx.transpose(0, 2, 1) + Jy @ Jy.transpose(0, 2, 1)
        t = np.linalg.solve(A + (0.1 * f + 1e-10)[:, None, None] * np.eye(m), v)
        X = normalize(X - (Jx.transpose(0, 2, 1) @ t)[:, :, 0])
        Y = normalize(Y - (Jy.transpose(0, 2, 1) @ t)[:, :, 0])

class Manifold:

    def __init__(self, d, m, seed):
        self.d = d
        self.m = m
        self.rng = np.random.default_rng(seed)
        self.S = bases(d)[0].reshape(-1, d * d)

    def samples(self, k):
        X = qmc.Sobol(self.d, rng=self.rng).random_base2(k)
        self.X = normalize(ndtri(X))

    def begin(self):
        return np.linalg.qr(self.rng.standard_normal((len(self.S), self.m)))[0].T

    def orth(self, H):
        return np.linalg.qr(H.reshape(self.m, -1).T)[0].T

    def mats(self, H):
        return (self.orth(H) @ self.S).reshape(self.m, self.d, self.d)

    def obj(self, H, tau, pow):
        """Smooth penalties for small singular values on Sobol points."""
        X = self.X
        d, m = (self.d, self.m)
        Q, R = np.linalg.qr(H.reshape(m, -1).T)
        A = Q.T @ self.S
        e = A.reshape(m * d, d)
        J = (X @ e.T).reshape(len(X), m, d)
        W = J.transpose(0, 2, 1) @ J + tau * np.eye(d)
        iW = np.linalg.inv(W)
        if pow < 0:
            if pow == -1:
                IW = iW
            else:
                IW = np.linalg.matrix_power(iW, -pow)
            trace = np.trace(IW, axis1=1, axis2=2).sum()
            GW = -2 * (iW @ IW) / trace
            f = -np.log(trace / len(X)) / pow
        else:
            logdet = np.linalg.slogdet(W)[1]
            if pow:
                f = logsumexp(-pow * logdet)
                w = np.exp(-pow * logdet - f)
                f = (f - np.log(len(X))) / pow
            else:
                f = -logdet.mean()
                w = np.full(len(X), 1.0 / len(X))
            GW = -2 * iW * w[:, None, None]
        g = ((J @ GW).reshape(len(X), m * d).T @ X).reshape(m, d * d) @ self.S.T
        g -= g @ Q @ Q.T
        return (f, np.linalg.solve(R, g).ravel())

    def score(self, H):
        A = self.mats(H)
        r = probe(A, self.rng, starts=120, steps=55)[0]
        return (np.percentile(r, [0, 20, 50, 80, 100]), sum(r < 1e-08))

    def loop(self, H, pow, tag):
        for tau, k, it in [(0.1, 9, 45), (0.03, 10, 70), (0.01, 11, 70), (0.003, 12, 65), (0.0008, 13, 45)]:
            self.samples(k)
            opt = minimize(self.obj, H.ravel(), args=(tau, pow), method='L-BFGS-B', jac=True, options={'maxiter': it, 'ftol': 1e-11})
            H = self.orth(opt.x)
            s, n = self.score(H)
            print(tag, tau, pow, '%.5f' % opt.fun, n, np.array2string(s, precision=2), flush=True)
        return H

def step(B, X, Y, steps=12, terminate=False):
    d = B.shape[1]
    m = len(B)
    L = B.transpose(1, 0, 2).reshape(d, -1)
    for i in range(steps + 1):
        Jx = (Y @ L).reshape(-1, m, d)
        Jy = (X @ L).reshape(-1, m, d)
        v = Jx @ X[:, :, None]
        f = (v * v).sum(axis=(1, 2))
        if i == steps or (terminate and i % 4 == 3 and (f.min() < 1e-21)):
            return (np.sqrt(f), X, Y)
        Jx -= v * X[:, None, :]
        Jy -= v * Y[:, None, :]
        A = Jx @ Jx.transpose(0, 2, 1) + Jy @ Jy.transpose(0, 2, 1)
        t = np.linalg.solve(A + (0.2 * f + 1e-12)[:, None, None] * np.eye(m), v)
        X = normalize(X - (Jx.transpose(0, 2, 1) @ t)[:, :, 0])
        Y = normalize(Y - (Jy.transpose(0, 2, 1) @ t)[:, :, 0])

class Flow(Manifold):

    def correction(self, B, X, Y, smooth):
        """Regularize and clip the zero-curve arc length derivative."""
        d, m = (self.d, self.m)
        L = B.transpose(1, 0, 2).reshape(d, -1)
        Jx = (Y @ L).reshape(-1, m, d)
        Jy = (X @ L).reshape(-1, m, d)
        J = np.concatenate((Jx, Jy), axis=2)
        Z = self.rng.standard_normal((len(X), 2, d))
        Z[:, 0] -= (Z[:, 0] * X).sum(axis=1)[:, None] * X
        Z[:, 1] -= (Z[:, 1] * Y).sum(axis=1)[:, None] * Y
        Z = Z.reshape(len(X), 2 * d, 1)
        Jt = J.transpose(0, 2, 1)
        W = J @ Jt
        t = Z - Jt @ np.linalg.solve(W + 1e-12 * np.eye(m), J @ Z)
        t = normalize(t[:, :, 0])
        q = 2 * ((t[:, :d] @ L).reshape(-1, m, d) @ t[:, d:, None])
        u = np.linalg.solve(W + smooth * np.eye(m), q)[:, :, 0]
        a = (np.sum(u ** 2, axis=1) + 1e-09) ** 0.5
        v = (X[:, :, None] * Y[:, None, :]).reshape(-1, d * d) @ self.S.T
        g = (u / (np.median(a) + a[:, None])).T @ v
        return (g / len(X), np.percentile(a, [20, 50, 80]), np.linalg.eigvalsh(W)[:, 0].mean())

    def optimize(self, H, n=80, steps=500, rate=0.03, tag='t', smooth=0.001):
        X = normalize(self.rng.standard_normal((n, self.d)))
        Y = normalize(self.rng.standard_normal((n, self.d)))
        vel = 0
        for i in range(steps):
            B = self.mats(H)
            f, X, Y = step(B, X, Y, steps=7)
            ok = f < 1e-06
            count = ok.sum()
            if i % 25 == 0 or count < 6:
                x = normalize(self.rng.standard_normal((100, self.d)))
                y = normalize(self.rng.standard_normal((100, self.d)))
                r, A, C = step(B, x, y, 28)
                nle = sum(r < 1e-08)
                print(tag, i, count, nle, '%.4g' % r.min(), '%.4g' % np.median(r), flush=True)
                if nle < 1:
                    x = normalize(self.rng.standard_normal((700, self.d)))
                    y = normalize(self.rng.standard_normal((700, self.d)))
                    r, A, C = step(B, x, y, 80, True)
                    if r.min() > 1e-07:
                        print('PROMISING', r.min(), flush=True)
                        return H
                if count < 6:
                    a = np.argsort(r)[:min(n, len(r))]
                    X, Y = (A[a], C[a])
                    ok = r[a] < 1e-06
                    count = ok.sum()
                    if not count:
                        continue
            grad, stats, quality = self.correction(B, X[ok], Y[ok], smooth)
            vel = 0.55 * vel + grad
            g = vel - vel @ H.T @ H
            Hnew = H + rate * g / (np.linalg.norm(g) + 0.01)
            eig, U = np.linalg.eigh(Hnew @ Hnew.T)
            H = U * eig ** (-0.5) @ U.T @ Hnew
            keep = int(n * 0.6)
            idx = self.rng.choice(np.nonzero(ok)[0], size=keep, replace=True)
            x = self.rng.standard_normal((n, self.d))
            y = self.rng.standard_normal((n, self.d))
            x[:keep] *= 0.05
            y[:keep] *= 0.05
            x[:keep] += X[idx]
            y[:keep] += Y[idx]
            X, Y = (normalize(x), normalize(y))
        return H

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["equivariant", "smooth", "flow"])
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--seed", type=int, default=241)
    args = parser.parse_args()
    print(args)
    if args.mode == "equivariant":
        T = terms()
        rng = np.random.default_rng(args.seed)
        best = -1
        for k in range(args.rounds):
            b, g = 10**rng.uniform(-1.5, 1.5, size=2) * rng.choice([-1, 1], size=2)
            B = T[0] + b*T[1] + g*T[2]
            B = normalize(B.reshape(11, -1)).reshape(11, 7, 7)
            assert np.allclose(B.reshape(11, -1) @ B.reshape(11, -1).T, np.eye(11))
            f = probe(B, rng)[0]
            if f.min() > best:
                best = f.min()
                print("record", k, b, g, "minimum residual", best, flush=True)
                if best > 1e-6:
                    print("retest", probe(B, rng, 400, 100)[0].min(), flush=True)
    elif args.mode == "smooth":
        p = Manifold(7, 11, args.seed)
        for i in range(args.rounds):
            p.loop(p.begin(), [-2, -1, 0, 1, 3, 8][i % 6], str(i))
    else:
        p = Flow(7, 11, args.seed)
        for i in range(args.rounds):
            p.optimize(p.begin(), n=90, steps=420, rate=[.025, .06, .12][i % 3],
                       tag=str(i), smooth=[.0001, .003][i % 2])


if __name__ == "__main__":
    main()

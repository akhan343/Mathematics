import itertools

import numpy as np
from scipy.optimize import minimize


def test(m, uniform=True, seed=42, count=200):
    rng = np.random.default_rng(seed)
    I = np.eye(3)
    n = m + 3
    tr = np.array(list(itertools.combinations(range(n), 3)))
    N = tr[(tr < 3).sum(1) >= 2]

    def c(y):
        A = np.concatenate((I, y[: m * 3].reshape(m, 3)))
        w = np.ones(n) / n if uniform else y[-1 - n : -1].copy()
        if not uniform:
            w /= w.sum()
        R = A.T @ (A * w[:, None])
        M = A[N]
        F = M.transpose(0, 2, 1) @ M - R
        return np.r_[
            1 - np.abs(np.linalg.det(A[tr[1:]])),
            np.linalg.eigvalsh(F)[:, 0] * (-1) - y[-1],
        ]

    bounds = [(-1, 1)] * (m * 3) + ([] if uniform else [(1e-5, 1)] * n) + [(-10, 1)]
    best = -10
    for t in range(count):
        y = np.r_[
            rng.uniform(-1, 1, m * 3), [] if uniform else rng.uniform(0.1, 1, n), 0
        ]
        q = minimize(
            lambda y: -y[-1],
            y,
            method="SLSQP",
            bounds=bounds,
            constraints={"type": "ineq", "fun": c},
            options={"ftol": 1e-11, "maxiter": 160},
        )
        if c(q.x).min() >= -1e-7 and q.x[-1] > best + 1e-8:
            best = q.x[-1]
            print(m, uniform, t, best, np.round(q.x, 6), flush=True)
        if best > 1e-6:
            break


if __name__ == "__main__":
    for m, u in [(3, False), (5, True), (3, True), (4, True), (6, True), (9, True)]:
        test(m, u, count=45)

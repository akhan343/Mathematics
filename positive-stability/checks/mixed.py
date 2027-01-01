"""Exact check of the failed order-three resolvent test.

The optional --seed-search reproduces the numerical sign-pattern search.
The small integer instance is generated separately by discovery/mixed.cpp.
"""
from itertools import combinations
import sys

import sympy as sy


def verify():
    A = sy.Matrix([[20, -4, -1], [-4, 1, -5], [-15, 3, 1]])
    for B in (A, A*A):
        minors = [B.extract(I, I).det() for k in range(1, 4) for I in combinations(range(3), k)]
        print(minors)
        assert min(minors) > 0
    P = A + 2*sy.eye(3)
    Q = A*A + 4*sy.eye(3)
    M = P[:1, :].col_join(Q[1:, :])
    assert M.det() == -24 and Q.det() == 9333
    entry = (P*Q.inv())[0, 0]
    assert entry == sy.Rational(-8, 3111)
    print("Mixed determinant", M.det(), "resolvent entry", entry)


def seed_search():
    import numpy as np
    from scipy.optimize import minimize

    rng = np.random.default_rng(480)
    indices = []
    for k in range(1, 4):
        I = np.array(list(combinations(range(3), k)))
        indices.append((I[:, :, None], I[:, None, :]))

    def minors(x):
        A = x.reshape((3, 3))
        M = np.stack([A, A@A])
        return np.concatenate([np.linalg.det(M[:, i, j]).ravel() for i, j in indices])

    def mixed(x):
        A = x.reshape((3, 3))
        I = np.eye(3)
        return np.linalg.det(np.r_[A[:1]+I[:1], (A@A)[1:]+I[1:]])

    def objective(x):
        margin = np.minimum(0, np.r_[minors(x)-.05, -mixed(x)-.05])
        return (margin*margin).sum() + 1.e-8*(x@x)

    for trial in range(64):
        start = rng.normal(size=(3, 3))+np.eye(3)*rng.uniform(.1, 1)
        result = minimize(objective, start.ravel(), method="L-BFGS-B",
                          options={"ftol": 1.e-12, "maxiter": 350})
        if mixed(result.x) < 0 and minors(result.x).min() > 0:
            print("Trial", trial, "minimum", minors(result.x).min(), "mixed", mixed(result.x))
            print(result.x.reshape((3, 3)))
            return
    print("No numerical hit in the tested starts.")


if __name__ == "__main__":
    verify()
    if "--seed-search" in sys.argv:
        seed_search()

"""Examine a numerical extremum and check a spectral identity for the exact frame.

Use --numeric with the .npy output of the 8, 13 experiment in search_sos.py.
No floating-point input is needed by the integer check.
"""
from argparse import ArgumentParser
import json
from pathlib import Path

import numpy as np

from search_sos import Problem


def numerical(path):
    problem = Problem(8, 13)
    X = np.load(path)
    B = X @ X.T / np.sum(X*X)
    b, h = np.linalg.eigh(B)
    t, s = np.linalg.eigh(problem.curvature(B))
    H = (h[:, -6:].T @ problem.skew).reshape(-1, 8, 8)
    M = s[:, :12].T @ problem.sym
    skew = problem.skew.reshape(-1, 8, 8)
    brackets = H[:, None] @ skew - skew @ H[:, None]
    flat = H.reshape(6, 64)
    linear = brackets.transpose(1, 0, 2, 3).reshape(28, 6, 64)
    linear -= linear @ flat.T @ flat
    left, sig, _ = np.linalg.svd(linear.reshape(28, -1), full_matrices=False)
    units = (left[:, -3:].T @ problem.skew).reshape(-1, 8, 8)
    comm = (H[:, None] @ H - H @ H[:, None]).reshape(36, 64)
    _, vals, U = np.linalg.svd(comm, full_matrices=False)
    P = U[:4].reshape(4, 8, 8)
    products = (P[:, None] @ units).reshape(12, 64)
    print("Numerical diagnostics, dependent on the local minimum")
    print("B eigenvalues", b)
    print("120 times T eigenvalues", 120*t)
    print("Infinitesimal stabilizer singular values", sig)
    print("Stabilizer matrix singular values", np.linalg.svd(units, compute_uv=False))
    print("Commutator singular values", vals)
    print("P overlap with H", np.linalg.norm(U[:4] @ flat.T))
    print("M overlap singular values", np.linalg.svd(M @ products.T, compute_uv=False))


def exact(path):
    data = json.loads(path.read_text())
    A = np.asarray(data["A"], dtype=np.int64).reshape(24, 64)
    w = np.asarray(data["w"], dtype=np.int64)
    norms = np.sum(A*A, axis=1)
    assert A.shape == (24, 64)
    assert np.max(abs(A)) <= 4 and np.max(abs(w)) <= 54
    assert np.array_equal(A @ A.T, np.diag(norms))
    assert np.array_equal(w*norms, np.repeat([240, -432, -48, -240], [12, 1, 5, 6]))

    # All projectors in the next calculation are scaled by 240.
    def proj(lo, hi):
        rows = A[lo:hi]
        return rows.T @ ((240 // norms[lo:hi])[:, None] * rows)

    M, I, Q, H = proj(0, 12), proj(12, 13), proj(13, 18), proj(18, 24)
    unit = np.eye(64, dtype=np.int64).reshape((8,)*4)
    sym = ((unit + unit.transpose(0, 1, 3, 2))*120).reshape(64, 64)
    rest = sym - M - Q - I
    T = H.reshape((8,)*4).transpose(0, 2, 1, 3).reshape(64, 64)
    assert np.array_equal(T @ sym, 12 * (-9*M + rest + 3*Q + 15*I))
    assert all(np.array_equal(D @ D, 240*D) for D in [M, rest, Q, I])
    print("Exact multiplicities for 20 times the unnormalized operator")
    for lam, proj_scaled in [(-9, M), (1, rest), (3, Q), (15, I)]:
        print(lam, np.trace(proj_scaled)//240)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--numeric", type=Path)
    parser.add_argument("--cert", type=Path, default=Path(__file__).resolve().parents[1]
                        / "certificates" / "eight.json")
    args = parser.parse_args()
    if args.numeric:
        numerical(args.numeric)
    exact(args.cert)


if __name__ == "__main__":
    main()

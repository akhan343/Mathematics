"""Probe asymmetric block diagonal triples. Test the full Jacobian modulo 17."""
import numpy as np, time, resource, sys
from dense_triples import certify, mat
rng = np.random.default_rng(734531)
p = 17
I = np.array([0] + [pow(i, -1, p) for i in range(1, p)])

def adj(P):
    return np.cross(P[:, [1, 2, 0]], P[:, [2, 0, 1]], axis=2) % p

def prod(P, V):
    return (P @ V[..., None])[..., 0] % p

def search(n):
    """Solve three off-diagonal equations for A. Test the rest and recover C."""
    P = rng.integers(0, p, size=(n, 3, 3))
    rows = np.array([0, 0, 1, 1, 2, 2])
    cols = np.array([1, 2, 0, 2, 0, 1])
    P = P[(P[:, rows, cols] != 0).all(axis=1) & (P[:, 0, 1] ** 2 % p != P[:, 1, 0] ** 2 % p)]
    T = adj(P)
    d = (T[:, 0] * P[:, 0]).sum(axis=1) % p
    Q = T * I[d, None, None] % p
    L = (P @ P.swapaxes(1, 2) @ P - Q) % p
    F = P[:, rows, :] * P.swapaxes(1, 2)[:, cols, :] % p
    G = F[:, :3]
    R = adj(G)
    h = (R[:, 0] * G[:, 0]).sum(axis=1) % p
    A = prod(R.swapaxes(1, 2), L[:, rows[:3], cols[:3]]) * I[h, None] % p
    passed = (h * d != 0) & (prod(F[:, 3:], A) == L[:, rows[3:], cols[3:]]).all(axis=1)
    for i in np.where(passed)[0]:
        C = np.diagonal(P[i] @ np.diag(A[i]) @ P[i] - L[i]) % p
        d = [int(x) for x in np.concatenate((A[i], C))]
        O = np.zeros((3, 3), dtype=int)
        X = mat(np.block([[P[i], O], [O, Q[i]]]).tolist())
        yield (d, X)
start = time.monotonic()
k = 0
for i in range(64):
    for d, x in search(60000):
        k += 1
        f = certify(d, x)
        if f:
            print(i, d, x)
            sys.exit()
print(k, 'singular', time.monotonic() - start, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

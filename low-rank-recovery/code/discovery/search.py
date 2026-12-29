"""Adversarial Grassmannian search and high-precision refinement of failures.

Only the exact checks in verify.py should be used to draw conclusions.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, localcontext
from itertools import combinations
import json
from pathlib import Path
import numpy as np


def retract(Q):
    T, R = np.linalg.qr(Q, mode="reduced")
    return T*np.sign(np.diag(R))


def adverse(Q, t, X, steps):
    """Alternate projection between a rank cone and a candidate kernel."""
    d = 7
    for it in range(steps+1):
        H = (X @ Q.T).reshape(-1, d, d)
        U, s, V = np.linalg.svd(H, full_matrices=False)
        Y = ((U[:, :, :t] * s[:, None, :t]) @ V[:, :t, :]).reshape(-1, d*d)
        if it < steps:
            X = Y @ Q
            X /= np.linalg.norm(X, axis=1, keepdims=True)
    E = H.reshape(-1, d*d) - Y
    return X, E, (E*E).sum(axis=1)


def samples(rng, n, k):
    X = rng.standard_normal((n, k))
    return X / np.linalg.norm(X, axis=1, keepdims=True)


def grassmannian(r, seed, rounds, m):
    rng = np.random.default_rng(seed)
    k = (7-2*r)**2+1
    Q = retract(rng.standard_normal((49, k)))
    old = samples(rng, m, k)
    trace = []
    strongest = None
    for it in range(rounds):
        X, E, f = adverse(Q, 2*r, np.vstack([old, samples(rng, m, k)]), 20)
        chosen = np.argsort(f)[:m]
        old = X[chosen]
        i = chosen[:8]
        score = float(f[i[0]])
        trace.append(score)
        if strongest is None or score > strongest[0]:
            strongest = score, Q.copy()
        # E is the component outside a best rank-t approximation.
        G = E[i].T @ X[i]
        G -= Q @ (Q.T @ G)
        Q = retract(Q + G*(0.05/np.linalg.norm(G)))
    return strongest[1], trace, rng


def initial(B, t, rng):
    """Seek an affine slice x[pivot]=1 and a chart of the kernel frame."""
    k, d, _ = B.shape
    Q, R = np.linalg.qr(B.reshape(k,-1).T, mode="reduced")
    X, _, f = adverse(Q, t, samples(rng, 64, k), 600)
    for i in np.argsort(f):
        x = np.linalg.solve(R, X[i])
        pivot = int(np.argmax(np.abs(x)))
        x /= x[pivot]
        M = np.einsum('a,aij->ij', x, B)
        V = np.linalg.svd(M, full_matrices=False)[2][:t]
        p = list(max(combinations(range(d), t), key=lambda j: abs(np.linalg.det(V[:, j]))))
        other = [a for a in range(d) if a not in p]
        Z = np.linalg.lstsq(M[:, p], -M[:, other], rcond=None)[0]
        yield pivot, p, np.r_[np.delete(x, pivot), Z.ravel()]


def real_system(B, t, pivot, p, z):
    k, d, _ = B.shape
    c = d-t
    x = np.insert(z[:k-1], pivot, 1.)
    Y = np.zeros((d, c))
    Y[p] = z[k-1:].reshape(t,c)
    Y[[a for a in range(d) if a not in p]] = np.eye(c)
    M = np.einsum('a,aij->ij', x, B)
    G = (np.delete(B, pivot, axis=0) @ Y).reshape(k-1, d*c).T
    return (M @ Y).ravel(), np.hstack((G, np.kron(M[:, p], np.eye(c))))


def find(B, t, rng):
    for pivot, p, z in initial(B, t, rng):
        for _ in range(25):
            F, J = real_system(B, t, pivot, p, z)
            if max(abs(F)) < 1e-9:
                return pivot, p, z
            if not np.isfinite(F).all() or max(abs(F)) > 1e6:
                break
            try:
                z = z - np.linalg.solve(J, F)
            except np.linalg.LinAlgError:
                break
    raise ArithmeticError("no isolated candidate collision found")


def high_system(basis, pivot, p, z):
    d = 7
    h = len(basis)-1
    c = d-len(p)
    x = list(z[:h])
    x.insert(pivot, D(1))
    Y = [[D(0)]*c for i in range(d)]
    for j, col in enumerate(p):
        Y[col] = z[h+j*c:h+(j+1)*c]
    for j, col in enumerate(i for i in range(d) if i not in p):
        Y[col][j] = D(1)
    F, J = [], []
    for i in range(d):
        M = [sum(xi*B[i*d+j] for xi, B in zip(x, basis)) for j in range(d)]
        for a in range(c):
            F.append(sum(M[j]*Y[j][a] for j in range(d)))
            J.append([sum(B[i*d+j]*Y[j][a] for j in range(d))
                      for l, B in enumerate(basis) if l != pivot] +
                     [M[j] if u == a else D(0) for j in p for u in range(c)])
    return F, J


def inverse(A):
    n = len(A)
    rows = [row + [D(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [z/rows[i][i] for z in rows[i]]
        for k in range(n):
            if k != i:
                v = rows[k][i]
                rows[k] = [a-v*b for a,b in zip(rows[k], rows[i])]
    return [row[n:] for row in rows]


def refine(basis, pivot, p, z):
    with localcontext() as ctx:
        ctx.prec = 90
        z = list(map(D, map(str,z)))
        for _ in range(6):
            F, J = high_system(basis, pivot, p, z)
            L = inverse(J)
            z = [u-sum(a*b for a,b in zip(row, F)) for u,row in zip(z,L)]
        S = 10**40
        freeze = lambda a: int((a*S).to_integral_value())
        return [freeze(a) for a in z], [[freeze(a) for a in row] for row in L]


def search(r, seed, rounds, m):
    Q, trace, rng = grassmannian(r, seed, rounds, m)
    # Rounding changes the space. Only this integer instance will be certified.
    B = np.rint(128*Q.T).astype(int)
    pivot, p, z = find(B.reshape(-1, 7, 7), 2*r, rng)
    point, L = refine(B.tolist(), pivot, p, z)
    return dict(r=r, basis=B.tolist(), pivot=pivot, columns=p,
                point=point, inverse=L), trace


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("."))
    ap.add_argument("--seed", type=int, default=17007)
    ap.add_argument("--rounds", type=int, default=40)
    ap.add_argument("--batch", type=int, default=32)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for r in (1,2):
        document, history = search(r, args.seed+r, args.rounds, args.batch)
        dest = args.out / f"attempt-{r}.json"
        dest.write_text(json.dumps(document, separators=(",",":"))+"\n")
        print(f"r={r}  sampled minimum at start {history[0]:.5g}, peak {max(history):.5g}",
              f"step {np.argmax(history)}; check the rounded proposal via verify.py")

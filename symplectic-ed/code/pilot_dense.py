"""Look for two dense symmetric orbits at one fixed diagonal modulo 17."""
from dense_triples import mat, certify, diag, P
import numpy as np, random, time

def search(d):
    """Use the transpose ratios for B and C, then solve for their diagonals from the symplectic equations."""
    a, c = (d[:3], d[3:])
    ix = [(0, 1), (0, 2), (1, 2)]
    ratio = lambda u, v: u * pow(v, -1, P) % P
    R = [ratio(a[i] - c[j], c[i] - a[j]) for i, j in ix]
    C = [ratio(a[j] - a[i], c[i] - c[j]) for i, j in ix]
    H, T = ([[0] * 3 for _ in range(3)], [[0] * 3 for _ in range(3)])
    for l, (i, j) in enumerate(ix):
        H[i][l] = (R[l] + C[l]) % P
        H[j][l] = (1 + R[l] * C[l]) % P
        T[l][i] = R[l]
        T[l][j] = -1
    if mat(H).rank() != 2 or not mat(T).det():
        return []
    u, _ = mat(H).nullspace()
    coef = np.array([int(u[i, 0]) for i in range(3)])
    if 0 in coef:
        return []
    inv = np.array([0] + [pow(i, -1, P) for i in range(1, P)])
    g2 = [i for i in range(1, P) if i < -i % P]
    g = np.array(np.meshgrid(g2, g2, range(1, P), g2)).reshape(4, -1)
    G, B, E = [np.zeros((g.shape[1], 3, 3), dtype=np.int64) for _ in range(3)]
    for l, (i, j) in enumerate(ix):
        G[:, i, j] = G[:, j, i] = g[l]
        E[:, i, j] = E[:, j, i] = C[l] * g[l] % P
        B[:, i, j] = coef[l] * g[3] * inv[g[l]] % P
        B[:, j, i] = R[l] * B[:, i, j] % P

    def tr(x):
        return x.swapaxes(1, 2)

    def solve(X, Y, T):
        I = np.asarray(mat(T).inv().tolist(), dtype=np.int64)
        v = Y @ X - X @ tr(Y)
        z = np.stack([v[:, i, j] * inv[Y[:, i, j]] % P for i, j in ix])
        X[:, range(3), range(3)] = (I @ z % P).T
    solve(G, B, T)
    for l, (i, j) in enumerate(ix):
        T[l][i] = int(inv[R[l]])
    solve(E, tr(B), T)
    passed = np.all((G @ E - B @ B - np.eye(3, dtype=int)) % P == 0, axis=(1, 2))
    o = []
    for i in np.where(passed)[0]:
        x = mat(np.block([[G[i], B[i]], [B[i].T, E[i]]]).tolist())
        try:
            if certify(d, x):
                o.append(x)
        except AssertionError:
            pass
    return o
if __name__ == '__main__':
    s = time.monotonic()
    rng = random.Random(19713)
    hits = 0
    for k in range(24000):
        d = rng.sample(range(P), 6) if k else [4, 3, 13, 7, 12, 1]
        q = search(d)
        if q:
            hits += 1
        if len(q) > 1:
            print(q)
            break
    print('trials', k + 1, 'hits', hits, 'multiple', len(q) > 1, 'seconds', time.monotonic() - s)

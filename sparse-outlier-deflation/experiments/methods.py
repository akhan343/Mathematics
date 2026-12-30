"""Reference iterations and arithmetic ledger for the KE-01 experiments.

All matrix inputs are CSR. The dense kernels use the scalar arithmetic model
documented in README.md. They make no claim to fast matrix multiplication.
"""
from dataclasses import dataclass, field
from time import perf_counter_ns
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp


@dataclass
class Ledger:
    field_ops: int = 0
    random_draws: int = 0
    roots: int = 0
    preparation: int = 0
    notes: dict = field(default_factory=dict)

    def charge(self, n):
        self.field_ops += int(n)

    def start(self):
        self.preparation = self.field_ops

    def inner(self, x, y):
        self.charge(2 * len(x))
        return x @ y

    def axpy(self, x, a, y):
        self.charge(2 * len(x))
        return x + a * y

    def energy(self, A):
        self.charge(2 * A.nnz)
        return np.bincount(A.tocoo().row, weights=A.data**2, minlength=A.shape[0])

    def mv(self, A, x):
        self.charge(2 * (A.nnz if sp.issparse(A) else A.size))
        return A @ x

    def mm(self, A, B):
        if sp.issparse(A) and sp.issparse(B):
            self.charge(2 * (np.diff(A.tocsc().indptr).astype(np.int64)
                             @ np.diff(B.tocsr().indptr).astype(np.int64)))
        elif sp.issparse(A):
            self.charge(2 * A.nnz * B.shape[1])
        else:
            assert not sp.issparse(B)
            self.charge(2 * A.size * B.shape[1])
        return A @ B

    def lu(self, A):
        n = A.shape[0]
        self.charge(n*(n-1)//2 + (n-1)*n*(2*n-1)//3)
        return la.lu_factor(A, check_finite=False)

    def solve(self, factors, b):
        n = len(b)
        self.charge(2*n*n - n)
        return la.lu_solve(factors, b, check_finite=False)

    def root(self, x):
        self.roots += int(np.size(x))
        return np.sqrt(x)

    def signs(self, rng, shape):
        self.random_draws += int(np.prod(shape))
        return rng.choice([-1., 1.], size=shape)


def peel(A):
    """Search increasing powers of two. Pivot columns first, then rows."""
    n = A.shape[0]
    d = 1
    while True:
        R = A
        layers = []
        for _ in range(2 * (2*n).bit_length()):
            initial = R.nnz
            if not initial:
                return d, layers
            for flip in [False, True]:
                D = R.T.tocsr() if flip else R
                mask = np.diff(D.tocsc().indptr) <= d
                E = D.tocoo()
                hit = mask[E.col]
                if not hit.any():
                    continue
                def take(ind):
                    return sp.csr_matrix((E.data[ind], (E.row[ind], E.col[ind])), D.shape)
                layers.append((take(hit), flip))
                R = take(~hit)
                if flip:
                    R = R.T.tocsr()
            if initial == R.nnz:
                break
        if not R.nnz:
            return d, layers
        d *= 2


def trim(A, k, c):
    """Factor retained coordinates as F G. Return beta and layer metadata."""
    n = A.shape[0]
    d, layers = peel(A)
    Fs, Gs, info = [], [], []
    beta = 0.
    for B, flip in layers:
        e = c.energy(B)
        # number with norm >= own norm, so an overflowing tie is dropped
        keep = (e > 0) & (n-np.searchsorted(np.sort(e), e, side="left") <= 2*d*k)
        m = float(e[~keep].max(initial=0.))
        beta += m
        idx = np.flatnonzero(keep)
        J = sp.csr_matrix((np.ones(len(idx)), (idx, np.arange(len(idx)))), (n, len(idx)))
        X, Y = J, B[idx, :]
        if flip:
            X, Y = Y.T, X.T
        Fs.append(X)
        Gs.append(Y)
        info.append((B, flip, m, len(idx)))
    c.charge(len(info)+2)
    beta *= len(layers) * d
    F, G = sp.hstack(Fs, format="csr"), sp.vstack(Gs, format="csr")
    c.notes.update(d=d, layers=len(info), rank_budget=2*d*k*len(info),
                   core=F.shape[1], beta=beta, factor_nnz=F.nnz+G.nnz)
    return F, G, beta, info


def marked(A, k, c):
    F, G, beta, _ = trim(A, k, c)
    if beta == 0:
        c.notes["route"] = "direct"
        return None
    if F.shape[1] == 0:
        c.notes["route"] = "scalar"
        def scale(y):
            c.charge(len(y))
            return y / beta
        return scale
    c.notes["route"] = "woodbury"
    T = c.mm(F.T, F).toarray()
    W = c.mm(G, G.T).toarray()
    K = c.mm(T, W)
    c.charge(len(K))
    K[np.diag_indices_from(K)] += beta
    factors = c.lu(K)

    def apply(y):
        z = c.solve(factors, c.mv(T, c.mv(G, y)))
        c.charge(2*len(y))
        return (y - c.mv(G.T, z)) / beta
    return apply


def orth(Y, c):
    """Two passes of modified Gram-Schmidt with a charged norm."""
    for i in range(Y.shape[1]):
        x = Y[:, i]
        for _ in range(2):
            for j in range(i):
                u = Y[:, j]
                x = c.axpy(x, -c.inner(x, u), u)
        s = c.root(c.inner(x, x))
        c.charge(len(x))
        Y[:, i] = x / s
    return Y


def rand_range(A, k, c, rng):
    """Construct an explicit deflation basis using one subspace iteration."""
    n = A.shape[0]
    p = min(n, k+3)
    Y = orth(c.mm(A.T, c.signs(rng, (n, p))), c)
    Y = orth(c.mm(A.T, orth(c.mm(A, Y), c)), c)
    Z = c.mm(A, Y)
    fac = c.lu(c.mm(Z.T, Z))
    mu = np.sort(c.energy(A))[n//2]
    c.notes.update(core=p)

    def apply(y):
        t = c.mv(Y.T, y)
        c.charge(n + p + p + n)
        return y / mu + c.mv(Y, c.solve(fac, t) - t / mu)
    return apply


def ridge(A, k, c, rng):
    """Small two-level ridge chain with a fixed Richardson polynomial."""
    e = c.energy(A)
    m = np.sort(e)[len(e)//2]
    u, v = 4*m, 16*m
    c.charge(2)

    def sample(lambda_):
        c.charge(len(e)*2)
        p = np.minimum(1., 2 * e / lambda_)
        c.random_draws += len(e)
        I = rng.random(len(e)) < p
        B = A[I, :].copy()
        B.data /= np.repeat(c.root(p[I]), np.diff(B.indptr))
        c.charge(B.nnz)
        return B
    B, D = sample(u), sample(v)
    c.notes.update(core=D.shape[0], layers=2, factor_nnz=B.nnz+D.nnz)
    H = c.mm(D, D.T).toarray()
    H[np.diag_indices_from(H)] += v
    c.charge(len(H))
    fac = c.lu(H) if len(H) else None

    def upper(y):
        if fac is None:
            c.charge(len(y))
            return y / v
        c.charge(2*len(y))
        return (y - c.mv(D.T, c.solve(fac, c.mv(D, y)))) / v

    def lower(y):
        z = np.zeros_like(y)
        for _ in range(4):
            q = c.axpy(c.mv(B.T, c.mv(B, z)), u, z)
            c.charge(len(y))
            z = c.axpy(z, 0.25, upper(y - q))
        return z
    return lower


def check(A, x, b, c):
    c.charge(len(b))
    r = b - c.mv(A, x)
    return c.inner(r, r)


def cgls(A, b, stop, c, cap):
    x = np.zeros_like(b)
    g, r = c.mv(A.T, b), b
    gamma, p = c.inner(g, g), g
    for i in range(1, cap+1):
        q = c.mv(A, p)
        den = c.inner(q, q)
        if den <= 0 or not np.isfinite(den) or gamma <= 0:
            return x, i-1, "breakdown"
        c.charge(1)
        a = gamma / den
        x = c.axpy(x, a, p)
        r = c.axpy(r, -a, q)
        if check(A, x, b, c) <= stop:
            return x, i, "residual"
        g = c.mv(A.T, r)
        new = c.inner(g, g)
        c.charge(1)
        p = c.axpy(g, new / gamma, p)
        gamma = new
    return x, cap, "cap"


def dual_cg(A, b, stop, apply, c, cap):
    """Track x=P^{-1} A^T y alongside the dual CG iteration."""
    x = np.zeros_like(b)
    r = p = b
    rr = c.inner(r, r)
    for i in range(1, cap+1):
        w = apply(c.mv(A.T, p))
        q = c.mv(A, w)
        den = c.inner(p, q)
        if den <= 0 or not np.isfinite(den) or rr <= 0:
            return x, i-1, "breakdown"
        c.charge(1)
        a = rr / den
        x = c.axpy(x, a, w)
        r = c.axpy(r, -a, q)
        if check(A, x, b, c) <= stop:
            return x, i, "residual"
        new = c.inner(r, r)
        c.charge(1)
        p = c.axpy(r, new / rr, p)
        rr = new
    return x, cap, "cap"


def kaczmarz(A, b, stop, c, rng):
    x = np.zeros_like(b)
    n = len(b)
    e = c.energy(A)
    dist = np.cumsum(e)
    c.charge(n)
    c.start()
    for sweep in range(40):
        c.random_draws += n
        c.charge(n)
        for j in np.searchsorted(dist, rng.random(n) * dist[-1], side="right"):
            s = slice(A.indptr[j], A.indptr[j+1])
            a, idx = A.data[s], A.indices[s]
            c.charge(2)
            x[idx] = c.axpy(x[idx], (b[j] - c.inner(a, x[idx]))/e[j], a)
        if check(A, x, b, c) <= stop:
            return x, n*(sweep+1), "residual"
    return x, n*40, "cap"


def sketch(n, k, rng, c):
    """Independent one-bucket signs per column in each of four bands."""
    s = 2*max(1, k)
    j = rng.integers(s, size=(4, n))
    c.random_draws += 4*n
    v = c.signs(rng, (4, n))
    return sp.csr_matrix((v.ravel(), ((j+s*np.arange(4)[:, None]).ravel(),
                                      np.tile(np.arange(n), 4))), shape=(4*s, n))


def principal(W, k, c):
    """Floating pivoted Schur elimination, bounded by the supplied rank."""
    X = W.copy()
    out = []
    c.charge(1)
    threshold = 1.e-12 * X.diagonal().max(initial=0.)
    for _ in range(k):
        j = int(X.diagonal().argmax())
        if X[j, j] <= threshold:
            break
        out.append(j)
        col = X[:, j].copy()
        c.charge(len(col) + 2*X.size)
        X -= np.outer(col/col[j], col)
        X[j, :] = X[:, j] = 0.
    return np.asarray(out, dtype=int)


def holden_flat(A, b, k, stop, c, rng, spd):
    """Holden §§4–5, known unit shift, capped experimental embeddings."""
    n = len(b)
    if spd:
        M, y = A, b
    else:
        M, y = c.mm(A.T, A).tocsr(), c.mv(A.T, b)
    R = (M - sp.eye(n, format="csr")).tocsr()
    c.charge(n)
    S = sketch(n, k, rng, c)
    F0 = c.mm(R, S.T)
    W0 = c.mm(S, F0).toarray()
    I = principal(W0, k, c)
    c.notes.update(core=len(I), route="unit_shift")
    if not len(I):
        c.start()
        return y, 0, "rank_zero"
    F = F0[:, I].tocsr()
    W = W0[np.ix_(I, I)]
    T = sketch(n, k, rng, c)
    G = c.mm(T, F).toarray()
    c.charge(2*W.size)
    fac = c.lu(W + c.mm(G.T, G) / 4)
    c.start()
    r = c.mv(F.T, y)
    z = np.zeros(len(I))
    p = c.solve(fac, r)
    rr = c.inner(r, p)
    x = y
    for i in range(1, len(I)+1):
        c.charge(len(I))
        q = c.mv(W, p) + c.mv(F.T, c.mv(F, p))
        den = c.inner(p, q)
        if den <= 0 or not np.isfinite(den) or rr <= 0:
            return x, i-1, "breakdown"
        c.charge(1)
        a = rr / den
        z = c.axpy(z, a, p)
        r = c.axpy(r, -a, q)
        c.charge(n)
        x = y - c.mv(F, z)
        if check(A, x, b, c) <= stop:
            return x, i, "residual"
        s = c.solve(fac, r)
        new = c.inner(r, s)
        c.charge(1)
        p = c.axpy(s, new/rr, p)
        rr = new
    return x, len(I), "cap"


def run(A, b, k, eps, method, seed):
    rng = np.random.default_rng(seed)
    t0 = perf_counter_ns()
    c = Ledger()
    norm2 = c.inner(b, b)
    c.charge(2)
    stop = eps*eps*norm2
    cap = len(b)
    if method == "cgls":
        c.start()
        x, it, tag = cgls(A, b, stop, c, cap)
    elif method == "kaczmarz":
        x, it, tag = kaczmarz(A, b, stop, c, rng)
    elif method.startswith("holden"):
        x, it, tag = holden_flat(A, b, k, stop, c, rng, method=="holden_spd")
    else:
        if method == "peel":
            prec = marked(A, k, c)
        elif method == "range":
            prec = rand_range(A, k, c, rng)
        elif method == "ridge":
            prec = ridge(A, k, c, rng)
        else:
            raise ValueError(method)
        if prec is None:
            fac = c.lu(A.toarray())
            c.start()
            x, it, tag = c.solve(fac, b), 0, "direct"
        else:
            c.start()
            x, it, tag = dual_cg(A, b, stop, prec, c, cap)
    normr = check(A, x, b, c)
    c.charge(1)
    rel = c.root(normr/norm2)
    elapsed = (perf_counter_ns()-t0)/1.e6
    return dict(method=method, seed=seed, iterations=it, exit=tag,
                relative_residual=rel, passed=int(normr <= stop),
                setup_ops=c.preparation, solve_ops=c.field_ops-c.preparation,
                field_ops=c.field_ops, roots=c.roots, draws=c.random_draws,
                wall_ms=elapsed, **c.notes)

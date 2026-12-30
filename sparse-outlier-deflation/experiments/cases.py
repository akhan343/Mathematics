"""Generate the KE-01 matrix and right-hand-side suite."""
from dataclasses import dataclass
from pathlib import Path
import hashlib
import numpy as np
import scipy.io as sio
from scipy.linalg import hadamard
import scipy.sparse as sp

SEED = 20261229
BASE = Path(__file__).resolve().parent


@dataclass
class Case:
    name: str
    A: sp.csr_matrix
    k: int
    rhs: str = "random"
    flat: str = ""
    eps: float = 1e-7


def normalize(A):
    M = sp.csr_matrix(A, dtype=float)
    M.sum_duplicates()
    M.sort_indices()
    M.eliminate_zeros()
    return M


def block(n=192, k=8, width=4, tail=2., top=128., gap=4., *,
          spd=False, spread=False, cluster=False):
    """Orthogonal block panels, optionally with a cyclic row permutation."""
    assert n % width == 0 and 0 <= k < n and tail >= 1
    assert k <= 1 or top >= gap*tail
    rng = np.random.default_rng(SEED + 10*n + width)
    outliers = np.geomspace(top, gap*tail, k)
    if cluster:
        outliers = top * (1 - 1.e-11*np.arange(k))
    s = np.geomspace(tail, 1., n-k)
    if spread:
        assert k <= n//width
        idx = np.arange(k)*width
    else:
        idx = np.arange(k)
    vals = np.empty(n)
    vals[idx] = outliers
    vals[np.setdiff1d(np.arange(n), idx)] = s
    blocks = []
    for ii in range(0, n, width):
        d = vals[ii:ii+width]
        U = np.linalg.qr(rng.normal(size=(width, width)))[0]
        if spd:
            # Avoid spurious roundoff entries in an exactly scalar block.
            M = np.eye(width)*d.min() + (U*(d-d.min())) @ U.T
            M = (M + M.T) / 2
        else:
            V = np.linalg.qr(rng.normal(size=(width, width)))[0]
            M = (U*d) @ V.T
        blocks.append(M)
    A = normalize(sp.block_diag(blocks, format="csr"))
    if not spd:
        A = A[np.roll(np.arange(n), 1)]
    return A


def coherence(left, right):
    """Matched support and spectrum. Change localization on each side."""
    rng = np.random.default_rng(SEED)
    h = hadamard(16) / 4.
    vals = np.geomspace(2., 1., 192)
    vals[::16][:4] = np.geomspace(128., 8., 4)
    blocks = []
    for v in vals.reshape(-1, 16):
        U = np.linalg.qr(np.eye(16)+1.e-3*rng.standard_normal((16, 16)))[0]
        V = np.linalg.qr(np.eye(16)+1.e-3*rng.standard_normal((16, 16)))[0]
        blocks.append(((U if left else h)*v) @ (V if right else h).T)
    A = normalize(sp.block_diag(blocks, format="csr"))
    return A[np.roll(np.arange(192), 1)]


def stars(n, k, intensity=0.4, top=256., mode='row', dense=False):
    """Upper triangular spike blocks, optional transpose or direct sum."""
    if mode == "mixed":
        assert not n % 2 and not k % 2
        R = stars(n//2, k//2, intensity, top, dense=dense)
        return normalize(sp.block_diag([R, R.T]))
    D = np.geomspace(top, 8, k)
    rng = np.random.default_rng(SEED + 101*n+k)
    if dense:
        W = rng.choice([-1., 1.], size=(k, n-k))
    else:
        W = np.eye(k)[np.arange(n-k)%k].T
    W = (D * intensity / np.linalg.norm(W, axis=1))[:, None] * W
    A = sp.bmat([[sp.diags(D), sp.csr_matrix(W)], [None, sp.eye(n-k)]], format="csr")
    return normalize(A if mode=="row" else A.T)


def benchmark(name):
    digests = {
        "bcsstk01": "567560f75b952d9c14c0d193ded5d80370d7ca26fe49f9e67deee55f22e55699",
        "west0479": "aa32caf765f8236338e4899ca8434fad56d524020b60a329671223e6c5d68027",
    }
    path = BASE / 'data' / (name+'.mtx.gz')
    if hashlib.sha256(path.read_bytes()).hexdigest() != digests[name]:
        raise ValueError("corrupt benchmark " + name)
    return normalize(sio.mmread(path))


def suite():
    for n in (64, 128, 256, 512, 1024):
        yield Case(f"size_{n}", block(n=n), 8)
    for w in (1, 2, 4, 8, 16, 32, 64, 192):
        yield Case(f"width_{w}", block(width=w), 8)
    for k in (0, 1, 2, 4, 16, 32, 64):
        yield Case(f"outliers_{k}", block(k=k), k)
    for s in (1., 1.01, 1.25, 3., 8., 16.):
        # Fix the smallest outlier, vary the rest of the spectrum.
        yield Case(f"tail_{s:g}", block(tail=s, gap=32/s), 8, flat="sv" if s==1 else "")
    for p in (4, 10, 14, 20, 30, 40):
        yield Case(f"scale_2^{p}", block(top=2.**p), 8)
    for gap in (1., 1.000001, 1.1, 1.5, 5., 20., 50.):
        yield Case(f"gap_{gap:g}" if gap!=1.000001 else "gap_1.000001", block(gap=gap), 8)
    yield Case("cluster", block(cluster=True), 8)
    for w in (4, 16, 24):
        for spread in (False, True):
            for spd in (False, True):
                if not spread and not spd and w in (4, 16):
                    continue  # already in the width sweep
                tag = f"{'spd' if spd else 'general'}_{'spread' if spread else 'packed'}_{w}"
                yield Case(tag, block(width=w, spd=spd, spread=spread), 8)
    for left in (0, 1):
        for right in (0, 1):
            yield Case(f"coherence_{left}{right}", coherence(left, right), 4)
    for w in (4, 24):
        for spd in (False, True):
            yield Case(f"flat_{'spd' if spd else 'general'}_{w}",
                       block(tail=1., width=w, spd=spd, spread=True), 8,
                       flat="spd" if spd else "sv")
    for mode in ("row", "column", "mixed"):
        for dense in (False, True):
            yield Case(f"{mode}_{'dense' if dense else 'disjoint'}",
                       stars(256, 8, mode=mode, dense=dense), 8)
    for intensity in (0.05, 1., 4., 16.):
        yield Case(f"shear_{intensity:g}", stars(192, 8, intensity), 8)
    for align in ("top", "outlier", "tail", "bottom"):
        yield Case(f"rhs_{align}", block(), 8, align)
    for eps in (1.e-3, 1.e-5, 1.e-9, 1.e-11):
        yield Case(f"eps_{eps:g}", block(), 8, eps=eps)
    for k in (4, 8, 16, 32):
        yield Case(f"localized_{k}", block(n=384, width=2, k=k, tail=1.5,
                                         top=2048., gap=16), k)
    for m in ("bcsstk01", "west0479"):
        A = benchmark(m)
        yield Case(m, A, 2 if m=="bcsstk01" else 8)
        # Controlled modification of a real support, separate from the raw input.
        yield Case(m+"_shift", normalize(A + 0.2*abs(A.data).max()*sp.eye(A.shape[0])), 4)


def diagnostics(case, frozen=None):
    A, k = case.A, case.k
    n = len(A.indptr)-1
    M = A.toarray()
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    assert s[-1] > 0
    g = np.random.default_rng(SEED + n).standard_normal(n)
    if case.rhs == 'top':
        b = U[:, 0]
    elif case.rhs == 'bottom':
        b = U[:, -1]
    elif case.rhs == 'outlier':
        b = U[:, :k] @ g[:k]
    elif case.rhs == 'tail':
        b = U[:, k:] @ g[k:]
    else:
        b = g
    b = b / np.linalg.norm(b) if frozen is None else frozen
    row = np.diff(A.indptr).astype(np.int64)
    col = np.diff(A.tocsc().indptr).astype(np.int64)
    mu_left = n/k * np.sum(U[:, :k]**2, axis=1).max() if k else None
    mu_right = n/k * np.sum(Vt[:k]**2, axis=0).max() if k else None
    diag = dict(case=case.name, n=n, N=A.nnz, k=k, eps=case.eps, rhs=case.rhs,
                unit_flat=case.flat, sigma_min=s[-1], sigma_tail=s[k],
                kappa_tail=s[k]/s[-1], kappa2=s[0]/s[-1],
                gap=s[k-1]/s[k] if k else None, row_max=row.max(), col_max=col.max(),
                row_sq=row@row, col_sq=col@col, mu_left=mu_left, mu_right=mu_right,
                outlier_alignment=np.linalg.norm(U[:, :k].T@b),
                symmetry_defect=np.linalg.norm(M-M.T)/np.linalg.norm(M),
                normality_defect=np.linalg.norm(M.T@M-M@M.T)/np.linalg.norm(M)**2)
    return b, diag

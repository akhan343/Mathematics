"""Stress-test a single transition to the masked terminal level.

These fixtures use dense direct ridge scores and experimental sampling rates.
This is a test of the transfer lemma, not an implementation of the complexity
theorem. Matrix formation and eigensolves used only to audit inequalities
are outside the sampling ledger.
"""
import argparse
from pathlib import Path
from time import perf_counter_ns

from run import write_csv
from cases import SEED, block, stars, benchmark
from methods import Ledger
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp


def fixtures():
    yield 'localized', block(n=128, k=2, width=1), 2
    yield 'mixed', stars(128, 4, mode='mixed'), 4
    yield 'row', stars(128, 2, mode='row'), 2
    yield 'column', stars(128, 2, mode='column'), 2
    yield 'spread', block(n=128, width=8, k=4, spread=True), 4
    yield 'dense', block(n=128, width=128, k=4), 4
    X = benchmark('bcsstk01')
    yield 'shifted_bcsstk01', X.toarray()+np.eye(X.shape[0]) * abs(X.data).max()*0.2, 2


def mask(A, k, R, c):
    if k*R >= len(A):
        return A
    heavy = np.count_nonzero(A, axis=0) > R
    Y = A.copy()
    Y[:, heavy] = 0.
    order = np.argsort(-(Y**2).sum(axis=1), kind="stable")
    c.charge(2*A.size)
    Y[order[min(len(A), 2*k*R):], :] = 0.
    Y[:, heavy] = A[:, heavy]
    return Y


def sample(X, shift, h, rng, c):
    n, m = X.shape
    G = c.mm(X.T, X)
    G[np.diag_indices_from(G)] += shift
    c.charge(m)
    if m:
        fac = c.lu(G)
        val = np.array([c.inner(x, c.solve(fac, x)) for x in X])
    else:
        val = np.zeros(n)
    c.charge(n)
    p = np.clip(h*val, 1.e-20, 1.)
    c.random_draws += n
    keep = rng.random(n) < p
    return keep, c.root(p[keep])


def gram(X, shift):
    return X.T@X + shift*np.eye(X.shape[1])


def span(F, G):
    if len(F) == 0:
        return 1., 1.
    w = la.eigvalsh(F, G)
    return float(w[0]), float(w[-1])


def okay(bounds):
    return bounds[0] >= 0.5 - 1.e-10 and bounds[1] <= 1.5 + 1.e-10


def trial(name, X, k, reps):
    A = X.toarray() if sp.issparse(X) else X
    n = len(A)
    N = np.count_nonzero(A)
    R = 1
    while R*k < n and R*R*k < N:
        R *= 4
    sigma = la.svdvals(A)[k]
    v = sigma**2 * R
    u = v/4
    out = []
    for h in (1, 4, 16):
        for t in range(reps):
            seed = SEED+100*t+h
            rng = np.random.default_rng(seed)
            start = perf_counter_ns()
            c = Ledger()
            M = mask(A, k, R, c)
            rows, pw = sample(M, v, h, rng, c)
            Bnext = M[rows, :] / pw[:, None]
            rows, pw = sample(A, u, h, rng, c)
            B = A[rows, :] / pw[:, None]
            D = np.vstack([B, Bnext])
            c.charge(D.size)
            cols, root = sample(D.T, u, h, rng, c)
            C = B[:, cols] / root
            F = Bnext[:, cols] / root
            c.charge(C.size+F.size)
            elapsed = (perf_counter_ns()-start)/1.e6
            # No diagnostic is used by either selection routine after this point.
            err = la.norm(A-M, ord=2)**2 / (2*v)
            assert err <= 1+1.e-8
            mr = span(gram(M, v), gram(A, v))
            assert mr[0] >= 0.2-1.e-8 and mr[1] <= 5+1.e-8
            row_lo = span(gram(B, u), gram(A, u))
            row_hi = span(gram(Bnext, v), gram(M, v))
            Ds = np.vstack([C, F])
            col = span(gram(Ds.T, u), gram(D.T, u))
            primal = span(gram(C, v), gram(F, v))
            passed = all(map(okay, (row_lo, row_hi, col)))
            distortion = max(primal[1], 1/primal[0])
            if passed:
                assert distortion <= 1.e3
            out.append(dict(case=name, seed=seed, n=n, N=N, k=k, R=R, h=h,
                            mask_nnz=np.count_nonzero(M), mask_error_ratio=err,
                            rows=B.shape[0], next_rows=Bnext.shape[0], cols=C.shape[1],
                            compressed_nnz=np.count_nonzero(Ds),
                            row_lo_min=row_lo[0], row_lo_max=row_lo[1],
                            row_hi_min=row_hi[0], row_hi_max=row_hi[1],
                            column_min=col[0], column_max=col[1],
                            premises=int(passed), primal_min=primal[0], primal_max=primal[1],
                            distortion=distortion, field_ops=c.field_ops, roots=c.roots,
                            draws=c.random_draws, wall_ms=elapsed))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path('results'))
    parser.add_argument('--seeds', type=int, default=8)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    records = [r for f in fixtures() for r in trial(*f, args.seeds)]
    write_csv(args.out/'stack.csv', records)
    for h in (1, 4, 16):
        rr = [z for z in records if z["h"]==h]
        ok = [z for z in rr if z['premises']]
        print(f"h={h}  premises met {len(ok)}/{len(rr)}  "
              f"max distortion under premises {max((z['distortion'] for z in ok), default=None)}")

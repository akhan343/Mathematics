"""Find two explicit nonzero minors for the rank-two projective bound.

The seed 20261219 was used for the initial search. The successful matrix
is given literally. Coordinates of a 4 by 4 matrix are in row-major order.
All arithmetic is modulo 1009. No numerical tolerances are used.
"""
import itertools
import json
import resource
import sys
import time
from pathlib import Path

import numpy as np
from flint import nmod_mat

p = 1009
U = np.array([[779, 213, 689, 717], [822, 16, 485, 113],
              [51, 450, 586, 970], [287, 423, 330, 967]], dtype=np.int64)
J = np.kron([[0, 1], [-1, 0]], np.eye(2, dtype=np.int64))


def generator(i):
    x = np.eye(4, dtype=np.int64)[i].reshape(2, 2)
    return np.block([[x-x.T, x+x.T], [-(x+x.T), x-x.T]])


def conditions(x, t):
    r = (t*U-x).T @ x @ J
    s = (t*U-x) @ x.T @ J
    return np.stack([x.T @ J @ x-t*t*J, x @ J @ x.T-t*t*J, r+r.T, s+s.T]).ravel() % p


def mon(k, d):
    return list(itertools.combinations_with_replacement(range(k), d))


def pivot_columns(a):
    red, rank = nmod_mat((a % p).tolist(), p).rref()
    return [next(j for j, v in enumerate(row) if v) for row in red.tolist()[:rank]]


def minor(a, rank):
    columns = pivot_columns(a)
    assert len(columns) == rank
    rows = pivot_columns(a[:, columns].T)
    assert len(rows) == rank
    det = int(nmod_mat(a[rows][:, columns].tolist(), p).det())
    assert det
    print("matrix", a.shape, "minor size", rank, "determinant", det)
    return {"rows": rows, "cols": columns, "det": det}


def macaulay(q, width, d):
    lookup = {t: i for i, t in enumerate(mon(width, d))}
    factors = mon(width, d-2)
    a = np.zeros((len(factors), len(q), len(lookup)), dtype=np.int64)
    for i, t in enumerate(factors):
        a[i][:, [lookup[tuple(sorted(t+r))] for r in mon(width, 2)]] = q
    return a.reshape(-1, len(lookup))


def polynomials(basis, scalars):
    f = np.stack([conditions(x, t) for x, t in zip(basis, scalars)])
    return np.stack([f[i] if i == j else
                     (conditions(basis[i]+basis[j], scalars[i]+scalars[j])-f[i]-f[j]) % p
                     for i, j in mon(len(basis), 2)]).T


def generate():
    c = np.array([a.ravel() % p for i in range(4)
                  for a in (generator(i) @ U, U @ generator(i))])
    b, dim = nmod_mat(c.tolist(), p).nullspace()
    assert dim == 8
    y = np.array(b.tolist(), dtype=np.int64).T[:dim].reshape(dim, 4, 4)
    assert not np.any((c @ y.reshape(8, 16).T) % p)
    indices = pivot_columns(c)
    free = sorted(set(range(16))-set(indices))
    assert np.array_equal(y.reshape(8, 16)[:, free], np.eye(8))
    print("orbit pivots", indices, "free", free)
    basis = np.concatenate([np.zeros((1, 4, 4), dtype=np.int64), y])
    q = polynomials(basis, [1]+[0]*8)
    selected = pivot_columns(q.T)
    assert len(selected) == 22
    print("quadratic rows", selected)
    d4 = minor(macaulay(q[selected], 9, 4), 463)
    # 0 is the homogenizing coordinate. Indices 1 through 16 label X
    # in row-major order. Nonpivot columns give the 32 selector rows.
    labels = [0]+[i+1 for i in free]
    words = [[labels[j] for j in a] for k, a in enumerate(mon(9, 4))
             if k not in d4["cols"]]
    assert len(words) == 32
    # Hyperplane t = y_0. Eliminate t before computing degree five.
    leading = polynomials(y, [1]+[0]*7)
    d5 = minor(macaulay(leading[selected], 8, 5), 792)
    return {"prime": p, "U": U.tolist(), "pivots": indices, "quadrics": selected,
            "basis": y.tolist(), "degree4": d4, "selectors": words, "section5": d5}


if __name__ == "__main__":
    start = time.perf_counter()
    result = generate()
    path = Path(__file__).resolve().parents[1] / "certificates" / "macaulay.json"
    if "--check" in sys.argv:
        assert json.loads(path.read_text()) == result
    else:
        path.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print("seconds", time.perf_counter()-start, "maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

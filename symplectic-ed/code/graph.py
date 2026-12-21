"""Discover the first graph relation by modular interpolation on exact samples.

Run from the workspace root with python3 symplectic-ed/code/graph.py.
--write replaces the rank-one discovery file. The default checks its bytes.
"""
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import platform
import resource
import sys
import time

import flint
import numpy as np

PRIME = 65537
SEED = 120319
OUTPUT = Path(__file__).resolve().parents[1] / "certificates" / "graph.json"


def samples(m, count):
    """Evaluate SP03.Sample.chart. Arithmetic is integral reduced modulo PRIME."""
    assert 1 <= m <= 4
    n = 2*m
    identity = np.eye(n, dtype=np.int64)
    J = np.vstack([identity[m:], -identity[:m]])
    X = np.repeat(identity[None, :, :], count, axis=0)
    rng = np.random.Generator(np.random.PCG64(SEED + m))
    word = rng.integers(0, PRIME, size=(4*m, count, n+1), dtype=np.int64)
    # realize acts on the tail first, then by the head transvection.
    for step in word[::-1]:
        c, v = step[:, :1], step[:, 1:]
        row = (v[:, None, :] @ J @ X) % PRIME
        X = (X + ((c*v) % PRIME)[:, :, None] * row) % PRIME
    M = rng.integers(0, PRIME, size=X.shape, dtype=np.int64)
    S = M - M.transpose(0, 2, 1)
    W = (J @ X @ S) % PRIME
    U = (X + W) % PRIME
    T = (W * W).sum(axis=(1, 2)) % PRIME
    # Each reduced dot product has at most 64 terms smaller than PRIME**2.
    assert 64 * PRIME**2 < 2**63
    assert not np.any((X.transpose(0, 2, 1) @ J @ X - J) % PRIME)
    assert not np.any(((W.transpose(0, 2, 1) @ X % PRIME) @ J + S) % PRIME)
    return np.column_stack([T, U.reshape(count, -1)])


def run(m, k):
    start = time.monotonic()
    n = 1 + 4*m*m
    width = comb(n+k, n)
    rows = width + 48
    data = samples(m, rows)
    powers = [w for d in range(k+1) for w in combinations_with_replacement(range(n), d)]
    assert len(powers) == width
    index = {w: i for i, w in enumerate(powers)}
    V = np.ones((rows, width), dtype=np.int64, order="F")
    for i, w in enumerate(powers[1:], 1):
        V[:, i] = V[:, index[w[:-1]]] * data[:, w[-1]] % PRIME
    matrix = flint.nmod_mat(V.tolist(), PRIME)
    basis, nullity = matrix.nullspace()
    digest = sha256(data.astype("<u4").tobytes()).hexdigest()
    print("m", m, "degree cutoff", k, "rows", rows, "columns", width,
          "rank mod p", width-nullity, "data SHA256", digest)
    print("wall seconds", round(time.monotonic()-start, 3))
    if m == 4:
        assert nullity == 0
        print("No graph relation through total degree two. This gives no rank-four count.")
        return
    assert nullity == 1
    norm = pow(int(basis[index[(0,)*4], 0]), -1, PRIME)
    vector = [int(basis[i, 0])*norm % PRIME for i in range(width)]
    assert not np.any((V @ np.array(vector, dtype=np.int64)) % PRIME)
    terms = [[*[w.count(i) for i in range(n)], a if a <= PRIME//2 else a-PRIME]
             for w, a in zip(powers, vector) if a]
    assert max(sum(row[:-1]) for row in terms) == k
    print("m=1 candidate support", len(terms), "monomials, signed lift pending independent verification")
    return {"variables": ["T", "U11", "U12", "U21", "U22"], "terms": terms}


if __name__ == "__main__":
    print("python3 symplectic-ed/code/graph.py")
    print(platform.platform(), "Python", platform.python_version(), "numpy", np.__version__,
          "python-flint", flint.__version__)
    print("Uniform residues modulo", PRIME, "PCG64 with seed", SEED, "+ m. Exact arithmetic.")
    raw = (json.dumps(run(1, 8), indent=1) + "\n").encode()
    if sys.argv[1:] == ["--write"]:
        OUTPUT.write_bytes(raw)
    else:
        assert not sys.argv[1:] and raw == OUTPUT.read_bytes()
    run(4, 2)
    print("No root approximations or isolated roots. Peak RSS in Darwin bytes",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


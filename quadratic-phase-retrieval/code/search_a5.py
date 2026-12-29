"""Construct the 8-dimensional integral certificate using the six-point A5 action.

The input data are the action and a choice of Clifford generators. There is no
input from a floating-point optimizer. The lattice step uses the LLL basis of
SymPy 1.14.0 to select a particular orthogonal frame. Other bases can lead to
different equivalent certificates. From the project directory, run

    python3 code/search_a5.py --out /tmp/eight.json

Pass --check PATH to compare with an existing JSON file by value.
"""
from argparse import ArgumentParser
from itertools import combinations, product
import json
from math import gcd, isqrt
from pathlib import Path

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form


PAIRS = list(combinations(range(6), 2))
MASKS = ((1, 1), (2, 3), (3, 6), (4, 7), (5, 4), (6, 5))


def clifford():
    """Six negative Clifford generators and a realization of bivectors."""
    gamma = np.zeros((6, 8, 8), dtype=int)
    for k, (i, j) in enumerate(MASKS):
        for a in range(8):
            gamma[k, a ^ i, a] = (-1) ** ((a & j).bit_count())
    identity = np.eye(8, dtype=int)
    for i, j in product(range(6), repeat=2):
        anticommutator = gamma[i] @ gamma[j] + gamma[j] @ gamma[i]
        assert np.array_equal(anticommutator, -2 * int(i == j) * identity)
    E = np.array([-gamma[i] @ gamma[j] if j < 5 else gamma[i] for i, j in PAIRS])
    J = np.linalg.multi_dot(gamma[:5])
    K = (identity + gamma[:5].sum(axis=0)) @ gamma[5]
    assert np.array_equal(J @ J, -identity)
    assert np.array_equal(K @ K, -6 * identity)
    assert np.array_equal(J @ K, -K @ J)
    return E.reshape(15, 64), np.asarray([J, K, J @ K])


def permutations():
    """The projective action of SL(2,5). The symbol 5 means infinity."""
    def mobius(x, a, b, c, d):
        p, q = (a*x+b, c*x+d) if x < 5 else (a, c)
        return (p * pow(q, -1, 5)) % 5 if q % 5 else 5

    group = {tuple(mobius(x, a, b, c, d) for x in range(6))
             for a, b, c, d in product(range(5), repeat=4)
             if (a*d-b*c) % 5 == 1}
    assert len(group) == 60
    return sorted(group)


def sectors():
    """Return spanning rows in three matrix spaces of dimensions 12, 6, 5."""
    E, units = clifford()
    P = np.zeros((15, 15), dtype=int)
    for g in permutations():
        fixed = sum(a == b for a, b in enumerate(g))
        chi = {6: 4, 2: 0, 0: 1, 1: -1}[fixed]
        for j, (i1, i2) in enumerate(PAIRS):
            a, b = g[i1], g[i2]
            P[PAIRS.index(tuple(sorted((a, b)))), j] += chi if a < b else -chi
    C = np.zeros((6, 15), dtype=int)
    for j, (a, b) in enumerate(PAIRS):
        C[a, j], C[b, j] = 1, -1
    W = 6 * np.eye(15, dtype=int) - C.T @ C
    D = 5 * W - 2 * P
    assert np.array_equal(P @ P, 15 * P) and np.trace(P) == 60
    assert np.array_equal(D @ D, 30 * D) and np.trace(D) == 180
    assert not np.any(D @ P)
    M = ((P @ E).reshape(-1, 1, 8, 8) @ units).reshape(-1, 64)
    H = D @ E
    Q = ((C @ E).reshape(-1, 8, 8) @ units[0]).reshape(-1, 64)
    return M, H, Q


def lattice(rows):
    """An LLL basis of the saturated integral row lattice."""
    rref, pivots = sp.Matrix(rows).rref()
    rows = rref[:len(pivots), :]
    den = sp.ilcm(*[z.q for z in rows])
    integral = (rows * den).applyfunc(int)
    basis = hermite_normal_form(integral).inv() * integral
    assert all(z.is_integer for z in basis)
    return np.array(basis.applyfunc(int).lll(), dtype=int)


def short_vectors(rows, max_norm, max_entry):
    """Enumerate primitive vectors up to sign by exact triangular bounds."""
    gram = sp.Matrix(rows @ rows.T)
    lower, diag = gram.LDLdecomposition(hermitian=False)
    n = len(rows)
    z = [0] * n

    def visit(i, budget):
        if i < 0:
            v = np.asarray(z, dtype=int) @ rows
            norm = int(v @ v)
            if (norm and 240 % norm == 0 and np.max(abs(v)) <= max_entry
                    and gcd(*v) == 1):
                yield v
            return
        y = sum((lower[j, i] * z[j] for j in range(i+1, n)), sp.S.Zero)
        # diag[i,i] * (z[i] + y)^2 <= budget
        a, b = int(y.p), int(y.q)
        h = isqrt(int(budget * (b*b) / diag[i, i]))
        lo = -((a + h) // b) if any(z[i+1:]) else 0
        hi = (h - a) // b
        for k in range(lo, hi+1):
            z[i] = k
            yield from visit(i-1, budget - diag[i, i] * (k + y)**2)

    yield from visit(n-1, sp.Integer(max_norm))


def orthogonal_frame(rows):
    """Find a clique of size dim(rows) for the zero-inner-product graph."""
    def cost(v):
        return 20 * int(np.sum(abs(v))) + int(v @ v)

    for upper, height in ((40, 1), (40, 2), (60, 2), (80, 2), (120, 3), (240, 4)):
        candidates = sorted(short_vectors(rows, upper, height), key=cost)
        if len(candidates) < len(rows):
            continue
        vectors = np.asarray(candidates)

        def extend(selected, pool):
            if len(selected) == len(rows):
                return vectors[selected]
            for k, i in enumerate(pool):
                if len(pool) - k < len(rows) - len(selected):
                    break
                tail = pool[k+1:]
                fits = tail[vectors[tail] @ vectors[i] == 0]
                result = extend(selected + [i], fits)
                if result is not None:
                    return result
            return None

        frame = extend([], np.arange(len(vectors)))
        if frame is not None:
            return frame
    raise ValueError("No orthogonal frame found in these search ranges")


def build():
    m, h, q = map(lattice, sectors())
    assert (len(m), len(h), len(q)) == (12, 6, 5)
    # Orthogonal components in these particular reduced lattice bases.
    blocks = [m[[0, 1, 9, 10]], m[[2, 3, 4, 5, 6, 7, 8]], m[[11]],
              h[[0, 4, 5]], h[[1, 2, 3]], q]
    frame = np.concatenate([orthogonal_frame(x) for x in blocks])
    A = np.vstack((frame[:12], np.eye(8, dtype=int).reshape(1, -1),
                   frame[18:], frame[12:18]))
    norms = np.sum(A**2, axis=1)
    assert np.array_equal(A @ A.T, np.diag(norms))
    scale = np.repeat([240, -432, -48, -240], [12, 1, 5, 6])
    assert not np.any(scale % norms)
    weights = scale // norms
    assert np.max(abs(A)) <= 4 and np.max(abs(weights)) <= 54
    err = (A.T @ (weights[:, None] * A) - 12 * np.eye(64, dtype=int))
    err = err.reshape((8,)*4)
    assert not np.any(err + err.transpose(2, 1, 0, 3))
    return {"A": A.reshape(-1, 8, 8).tolist(), "w": weights.tolist(), "c": 12}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    data = build()
    if args.check:
        expected = json.loads(args.check.read_text())
        if any(data[k] != expected[k] for k in data):
            raise ValueError("Different integral frame or weights")
        print("All generated entries and weights match.")
    if args.out:
        args.out.write_text(json.dumps(data) + "\n")
    print("SymPy", sp.__version__, "NumPy", np.__version__)
    print("Weights", *data["w"])
    print("Verified 4096 integer tensor identities, c =", data["c"])


if __name__ == "__main__":
    main()

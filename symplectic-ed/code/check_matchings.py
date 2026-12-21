"""Replay all full 64 by 64 Jacobians. Independent of matching construction.

Each nonzero determinant modulo p certifies a unique lift to the p-adic
residue ball. See the manuscript for transfer to complex numbers.
"""
from math import isqrt
from pathlib import Path
import json
from flint import nmod_mat

SOURCE = Path(__file__).resolve().parents[1] / "certificates" / "matchings.json"


def check():
    data = json.loads(SOURCE.read_bytes())
    p, d = data["p"], data["diagonal"]
    assert type(p) is int and p == 10007
    assert all(p % q for q in range(2, isqrt(p)+1))
    assert all(type(x) is int for x in d)
    assert d == [9664, 5653, 9730, 3360, 10, 21, 924, 1982]
    n = len(d)
    m = n//2
    J = nmod_mat([[int(i+m == j)-int(j+m == i) for j in range(n)]
                  for i in range(n)], p)
    U = nmod_mat([[int(i == j)*d[i] for j in range(n)] for i in range(n)], p)
    basis = [nmod_mat(n, n, [int(i == j) for i in range(n*n)], p)
             for j in range(n*n)]
    seen = set()
    for k, entries in enumerate(data["matrices"]):
        assert len(entries) == n and all(len(row) == n for row in entries)
        key = tuple(z for row in entries for z in row)
        assert all(type(z) is int and 0 <= z < p for z in key)
        assert key not in seen
        seen.add(key)
        X = nmod_mat(entries, p)
        W = (U-X).transpose()
        assert X.transpose()*J*X == J
        R = W*X*J
        assert R == -R.transpose()
        columns = []
        for H in basis:
            A = H.transpose()*J*X + X.transpose()*J*H
            B = (W*H-H.transpose()*X)*J
            columns.append((A+B+B.transpose()).entries())
        # Columns are stored as rows. Transposition preserves the determinant.
        assert int(nmod_mat(columns, p).det()) != 0, ("singular", k)
    assert len(seen) == 1216
    print("Matching replay", len(seen), "distinct nonsingular full-system roots modulo", p)
    print("Matching replay gives a lower bound only. No completeness test.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    check()

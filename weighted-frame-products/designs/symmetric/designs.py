#!/usr/bin/env python3
"""Real symmetric conference cores. All checks use Python integer arithmetic."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def gritsenko():
    """The Gritsenko conference graph on two regular quaternion orbits and one fixed vertex."""
    def mul(x, y):
        # The elements are a^i b^j, encoded as i+16j.  b²=a⁸, ba=a⁻¹b.
        j, i = divmod(x, 16)
        l, k = divmod(y, 16)
        return (i + (-1)**j*k + 8*j*l) % 16 + 16*(j ^ l)

    # Edge representatives translated to these coordinates, see README.
    masks = {(0, 0): 0xc200c118, (0, 1): 0x6bb49a8c, (1, 1): 0x84610620}
    mat = [[int(i != j) for j in range(65)] for i in range(65)]

    def edge(i, j):
        mat[i][j] = mat[j][i] = -1

    for g in range(32):
        edge(0, 1+g)
        for (s,t), bits in masks.items():
            for h in range(32):
                if (bits >> h) & 1:
                    edge(1+32*s+g, 1+32*t+mul(g,h))
    return mat


def verify(mat, q):
    if len(mat) != q or any(len(row) != q for row in mat):
        raise ValueError("shape")
    for i,row in enumerate(mat):
        if sum(row) != 0:
            raise ValueError(("row sum", i))
        for j,val in enumerate(row):
            if val != mat[j][i] or abs(val) != int(i!=j):
                raise ValueError(("symmetry or alphabet",i,j))
            if sum(val * mat[k][j] for k,val in enumerate(row)) != q*int(i==j)-1:
                raise ValueError(("matrix square",i,j))


def main():
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Usage: python3 designs.py [--write]")
    for q,gen in [(65,gritsenko)]:
        mat = gen()
        verify(mat,q)
        path = HERE/f"{q}.txt"
        data = ''.join(''.join('0+-'[v] for v in row)+'\n' for row in mat).encode('ascii')
        if sys.argv[1:]:
            path.write_bytes(data)
        if path.read_bytes() != data:
            raise ValueError(f"{q}.txt differs from regenerated data")
        print(f"{q}: verified")


if __name__ == "__main__":
    main()

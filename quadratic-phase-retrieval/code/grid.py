"""Exact finite grid check from FR11.Grid.criterion. Pure Python integers.

The default runs a small pass, a genuine failure and an inconclusive
coarse-grid example. For custom inputs use --file path.json --size N.
The input is a JSON object whose "A" list contains the measured rows only.
"""
from fractions import Fraction
from itertools import product, combinations_with_replacement
import argparse
import json
from pathlib import Path


def boundary(d, n):
    # First coordinate at the boundary gives a disjoint partition into faces.
    for i in range(d):
        for prefix in product(range(-n+1, n), repeat=i):
            for suffix in product(range(-n, n+1), repeat=d-i-1):
                # Central symmetry removes the opposite faces.
                yield prefix + (n,) + suffix


def check(A, n):
    if not A or not A[0] or type(n) is not int or n < 1:
        raise ValueError("a positive grid size and nonempty family are required")
    d = len(A[0])
    if any(len(B) != d or any(len(row) != d for row in B) for B in A):
        raise ValueError("expected square matrices of the same size")
    if any(type(B[i][j]) is not int or B[i][j] != B[j][i]
           for B in A for i in range(d) for j in range(d)):
        raise ValueError("expected symmetric integer matrices")
    threshold = [2*n*sum(abs(x) for row in B for x in row) for B in A]
    # Each form is symmetric. Exchanging u,v preserves every check.
    for u, v in combinations_with_replacement(boundary(d, n), 2):
        for B, t in zip(A, threshold):
            r = sum(a*b*x for a, row in zip(u, B) for b, x in zip(v, row))
            if abs(r) > t:
                break
        else:
            return False, (u, v)
    return True, Fraction(1, d*d*n**4)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--file", type=Path)
    p.add_argument("--size", type=int, default=6)
    args = p.parse_args()
    if args.file:
        A = json.loads(args.file.read_text())["A"]
        passed, result = check(A, args.size)
        print("certified lower bound" if passed else "inconclusive at", result)
        return
    # Real and imaginary parts of z^2.
    A = [[[1, 0], [0, -1]], [[0, 1], [1, 0]]]
    for B, n, expected in ((A, 6, True), (A[:1], 6, False), (A, 2, False)):
        passed, result = check(B, n)
        if passed != expected:
            raise ArithmeticError((B, n, passed, result))
        print("d=2, m=%d, N=%d" % (len(B), n),
              "certified squared margin" if passed else "inconclusive at", result)
    print("The last failure uses the same family that passed the first test.")


if __name__ == "__main__":
    main()

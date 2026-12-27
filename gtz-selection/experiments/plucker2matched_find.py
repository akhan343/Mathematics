"""Search rational polynomial certificates for matched doubles.

Usage with NumPy, SciPy and SymPy
  python3 -IB experiments/plucker2matched_find.py > /tmp/new-matched.txt

The script follows the archived chart choices and degree limits.
It does not read the archived coefficients. Results can vary between
versions of HiGHS. Independent validation uses plucker2matched.py.
"""
from functools import lru_cache
from itertools import combinations_with_replacement as monomials
from math import gcd
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2matched import charts, check, polynomials


@lru_cache(None)
def template(dx, dy):
    def basis(a, b):
        return [(i, j) for i in monomials(range(7), a) for j in monomials(range(4), b)]

    rows = {key: n for n, key in enumerate(basis(dx, dy))}
    variables = [(i, j, h) for i, j in basis(dx-2, dy-2) for h in range(7)]
    row = np.array([[rows[tuple(sorted(i+a)), tuple(sorted(j+b))]
                     for a, b in basis(2, 2)] for i, j, _ in variables]).flatten()
    col = np.repeat(np.arange(len(variables)), len(basis(2, 2)))
    rhs = np.zeros(len(rows))
    for j in range(4):
        rhs[rows[(0,)*dx, (j,)*dy]] = -1
    return variables, row, col, rhs


def coefficients(mode, order, split):
    all_pairs = [(i, j) for i in monomials(range(7), 2) for j in monomials(range(4), 2)]

    def vector(form):
        terms = {(a, b): value for a, b, value in form}
        return [terms.get(k, 0) / 4 for k in all_pairs]
    return np.array([vector(form) for form in polynomials(mode, order, split)])


def optimize(matrix, dx, dy):
    variables, row, col, rhs = template(dx, dy)
    data = np.tile(matrix.flatten(), len(variables)//7)
    H = coo_matrix((data, (row, col)), shape=(len(rhs), len(variables))).tocsr()
    H.eliminate_zeros()
    r = linprog(np.ones(len(variables)), A_ub=H, b_ub=rhs)
    if not r.success:
        return
    use = np.where(r.x > 1e-7)[0]
    H = H[:, use].toarray()
    # Reconstruct a nonsingular subsystem of active constraints exactly.
    active = np.where(abs(H@r.x[use] - rhs) < 1e-7)[0]
    pivot = qr(H[active].T, mode="economic", pivoting=True)[2][:len(use)]
    support = active[pivot]

    def integer_matrix(a):
        return DomainMatrix.from_list(np.array(4*a, dtype=int).tolist(), ZZ)

    A = integer_matrix(H[support])
    if A.shape[0] != A.shape[1] or not A.det():
        return
    solution, denominator = A.solve_den(integer_matrix(rhs[support, None]), method="rref")
    weights = [int(x[0]) for x in solution.to_list()]
    scale = gcd(*weights) * (1 if denominator > 0 else -1)
    if scale:
        return {variables[v]: weight//scale for v, weight in zip(use, weights)}


def solve(mode, order, split):
    matrix = coefficients(mode, order, split)
    for dx, dy in [(2,2), (2,3), (3,2), (3,3), (3,4), (4,3), (4,4)]:
        terms = optimize(matrix, dx, dy)
        if terms:
            try:
                check(mode, order, split, terms)
            except ArithmeticError:
                continue
            return terms
    raise ArithmeticError(("no proposal", mode, order, split))


def main():
    splits = {
        (2, 3, 4, 5, 1, 6), (2, 3, 4, 5, 6, 1), (2, 3, 4, 6, 5, 1),
        (2, 5, 3, 6, 1, 4), (2, 5, 3, 6, 4, 1),
        (3, 2, 4, 5, 6, 1), (3, 2, 4, 6, 1, 5), (3, 2, 4, 6, 5, 1),
    }
    for mode, order in charts():
        pieces = [(0,1), (1,0)] if mode == 0 and order in splits else [()]
        for split in pieces:
            terms = solve(mode, order, split)
            print(repr((mode, order, split, terms)), flush=True)


if __name__ == "__main__":
    main()

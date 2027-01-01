"""Exact check of the diagonal-scaling and two-deletion obstruction."""
from itertools import combinations, permutations
from math import prod


A = [[3, -20, 1, 3, -8],
     [0, 4, 6, -3, -16],
     [-6, 1, 6, -16, 2],
     [18, 7, -1, 46, -12],
     [0, -7, -17, 9, 46]]


def det_principal(M, I):
    return sum((-1)**sum(x > y for x, y in combinations(p, 2)) *
               prod(M[i][j] for i, j in zip(I, p)) for p in permutations(I))


def check(M):
    coeffs = [1]
    minima = []
    for k in range(1, len(M)+1):
        minors = [det_principal(M, I) for I in combinations(range(len(M)), k)]
        if min(minors) <= 0:
            raise ValueError('Nonpositive principal minor')
        coeffs.append(sum(minors))
        minima.append(min(minors))
    print('Minimum by size', minima)
    print('Coefficients of det(xI+M)', coeffs)
    return coeffs


def unstable(M):
    _, a, b, c, *_ = check(M)
    print('Second Hurwitz determinant', a*b-c)
    if a*b >= c:
        raise ValueError('No obstruction from the second Hurwitz determinant')
    # If every eigenvalue has nonnegative real part, det(xI+M) is a
    # product of linear and quadratic factors with nonnegative coefficients.
    # Each has ab-c >= 0, using zero coefficients for missing terms.
    # On multiplication the ab-c values add, plus a1*a2*(a1+a2).


if __name__ == '__main__':
    print('A')
    check(A)
    print('A squared')
    check([[sum(x*y for x, y in zip(row, col)) for col in zip(*A)] for row in A])
    print('Leading principal block')
    unstable([row[:3] for row in A[:3]])
    print('D times A')
    unstable([[d*x for x in row] for d, row in zip([1000, 1000, 1000, 1, 1], A)])

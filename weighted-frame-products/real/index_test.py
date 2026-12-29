"""Small characteristic-two elimination test. This is exploratory only."""
from itertools import combinations

import sympy as sp


def test_order(n):
    # A common translation of all x and y variables sets the last x to zero.
    x = (*sp.symbols(f'x1:{n}'), sp.Integer(0))
    y = sp.symbols(f'y1:{n+1}')
    pairs = list(combinations(range(n), 2))
    relations = [(x[i] + y[j]) * (x[j] + y[i]) for i, j in pairs]
    candidate = sp.prod(x[i] + x[j] for i, j in pairs)
    basis = sp.groebner(relations, *x[:-1], *y, modulus=2, order='grevlex')
    _, remainder = basis.reduce(candidate.expand())
    return len(basis), remainder == 0


if __name__ == '__main__':
    for n in (3, 4, 5):
        print('start', n, flush=True)
        print(n, *test_order(n), flush=True)

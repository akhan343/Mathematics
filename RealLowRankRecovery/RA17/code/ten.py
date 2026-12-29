"""Symbolic integer rank-one recovery systems for every even d >= 4.

See research/ten.md for the conventional mathematical proof and decoding.
No numerical approximations are used. Python 3.10+ standard library.
"""
import argparse
from itertools import product
import json
from math import comb


def residual(n, c, i, j):
    """Coefficients of X[i,j] - E_c(X)[i,j] outside the initial square."""
    offset = j - i
    ell = max(0, c - abs(offset))
    t = min(i, j)
    row = {(i, j): 1}
    for k in range(ell):
        a = k + max(-offset, 0)
        b = k + max(offset, 0)
        row[a, b] = (-1)**(ell-k) * comb(t, k) * comb(t-k-1, ell-k-1)
    return row


def tests(n):
    """Pairs of sparse coefficient dictionaries a,b or u,v."""
    yield 'A', {(i, i): 1 for i in range(n)}, {}
    for i in range(n):
        for j in range(max(i, n-2), n):
            w = residual(n, n-2, i, j)
            real, imag = {}, {}
            for (r, c), x in w.items():
                # 2K = (Im A + Im A^T) + i (Re A^T - Re A)
                real[r, c] = real.get((r, c), 0) + x
                real[c, r] = real.get((c, r), 0) + x
                imag[c, r] = imag.get((c, r), 0) + x
                imag[r, c] = imag.get((r, c), 0) - x
            yield 'A', {}, real
            if i != j:
                yield 'A', imag, {}
    for i, j in product(range(n), repeat=2):
        if max(i, j) == n-1:
            yield 'B', residual(n, n-1, i, j), {}


def matrices(n):
    """Output the three block formulas in the order in research/ten.md."""
    for k, (kind, a, b) in enumerate(tests(n)):
        def cell(i, j, pattern):
            block = 2*(i//n) + j//n
            signed = pattern[block]
            second = abs(signed)-1
            sign = 1 if signed > 0 else -1
            index = (2*k+second)*n*n + (i%n)*n + j%n
            return [sign * (a, b)[second].get((i%n, j%n), 0), sign*(index+1)]
        patterns = [(1, -2, 2, 1)] if kind == 'A' else [(1, -2, -2, -1), (2, 1, 1, -2)]
        for pattern in patterns:
            yield [[cell(i, j, pattern) for j in range(2*n)] for i in range(2*n)]


def generate(d):
    if d % 2 or d < 4:
        raise ValueError('d must be even and at least four')
    n = d//2
    return {
        'd': d, 'rank': 1, 'n': n, 'rows': 4*d-5, 'p': 2*n*n*(6*n-4),
        'D': '(p+1)*5^(p-1)', 'L': 'binomial(5*D+p-1,p-1)', 'W': 'n^(n+4)',
        'T': '2+L!*W^(D*L)+2^(20*n^2*3^(2*n))', 'E': '(D+1)^(p-1)',
        'decode [b,h]': 'b*T^E+sign(h)*T^(E-(D+1)^(abs(h)-1))',
        'measurements': list(matrices(n)),
    }


def demand(value):
    if not value:
        raise ValueError('failed symbolic transcription check')


def check(n):
    """Check the formula at every matrix unit before inserting powers of T."""
    data = generate(2*n)
    rows = data['measurements']
    demand(len(rows) == 8*n-5 == data['rows'])
    demand(len(rows[0]) == 2*n)
    demand(len(rows[0][0]) == 2*n)
    demand(len(rows[0][0][0]) == 2)
    # Sample all diagonal positions and monomials, including degree zero.
    for c in (n-2, n-1):
        for i, j in product(range(n), repeat=2):
            if max(i, j) >= c:
                weights = residual(n, c, i, j)
                demand(weights[i, j] == 1)
                demand(all(a-b == i-j for a, b in weights))
                for degree in range(max(0, c-abs(i-j))):
                    demand(sum(w*min(a, b)**degree for (a, b), w in weights.items()) == 0)
    # Check K and B residuals on the two complex coordinate directions
    # by independently extracting the Hermitian and anti-Hermitian parts.
    basis = list(tests(n))
    for i, j, part in product(range(n), range(n), range(2)):
        w = (i, j)
        expect_a = [int(i == j and part == 0)]
        expect_b = []
        for k, l in product(range(n), repeat=2):
            if k <= l and max(k, l) >= n-2:
                row = residual(n, n-2, k, l)
                coeff = row.get(w, 0)
                adj = row.get((j, i), 0)
                expect_a.append(part*(coeff+adj))
                if k != l:
                    expect_a.append((1-part)*(adj-coeff))
            if max(k, l) == n-1:
                expect_b.append(residual(n, n-1, k, l).get(w, 0)*(1-part))
        demand(expect_a == [test[part+1].get(w, 0) for test in basis if test[0] == 'A'])
        demand(expect_b == [test[part+1].get(w, 0) for test in basis if test[0] == 'B'])
    # At a real unit, the doubled A, B entries are Gaussian units.
    counts = [0]*data['p']
    for i, j in product(range(2*n), repeat=2):
        a0 = ((1, 0), (0, -1), (0, 1), (1, 0))[2*(i//n)+j//n]
        b0 = ((1, 0), (0, 1), (0, 1), (-1, 0))[2*(i//n)+j//n]
        z = (i%n, j%n)
        offset = z[0]*n+z[1]
        index = 0
        for k, (kind, a, b) in enumerate(basis):
            def outputs(x, y):
                if kind == 'A':
                    return [x*a0[0]+y*a0[1]]
                return [x*b0[0]-y*b0[1], x*b0[1]+y*b0[0]]
            expected = outputs(a.get(z, 0), b.get(z, 0))
            for t, value in enumerate(expected):
                x, h = rows[index][i][j]
                demand(x == value and h != 0)
                label = abs(h)-1
                counts[label] += 1
                k1, offset1 = divmod(label, n*n)
                demand(offset == offset1 and k == k1//2)
                multiplier = outputs(1-k1%2, k1%2)[t]
                demand(multiplier == (1 if h > 0 else -1))
                index += 1
        demand(index == len(rows))
    demand(counts == [2]*((4*n-3)*2*n*n)+[4]*((2*n-1)*2*n*n))
    demand(max(abs(b) for row in rows for values in row for b, _ in values) <= 2*n**n)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d', type=int, nargs='?', default=10)
    parser.add_argument('--test', action='store_true')
    args = parser.parse_args()
    if args.test:
        for n in range(2, 9):
            check(n)
        print('Symbolic conversion and interpolation checks passed at d = 4, 6, ..., 16.')
    else:
        print(json.dumps(generate(args.d)))


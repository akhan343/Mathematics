"""Exact discovery and verification for four quaternionic Hopf blocks.

From the project directory:
    python3 code/search_hopf.py --scan --write certificates/hopf.json
    python3 code/search_hopf.py --check certificates/hopf.json

Uses the standard library and SymPy. The 12 matrices implement the doubled
quadratics, ordered by row and then i, j, k. Their entries are integers.
"""
import argparse
import itertools
import json
from pathlib import Path

import sympy as sp


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return sp.Matrix([a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                      a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f])


def star(x):
    return sp.Matrix([x[0], -x[1], -x[2], -x[3]])


ONE, I, J, K = (sp.eye(4)[:, j] for j in range(4))
P = (ONE + I + J + K) / 2
a, b, c, d = sp.symbols("a b c d")
axes = (I, J, K, -I)


def equations(p, last_axis):
    return (a*I-c*K, b*J-c*K, a*I-d*last_axis, b*mul(p, J)-d*mul(last_axis, p))


def determinant(p, last_axis):
    l, r, m, n = equations(p, last_axis)
    return sp.expand(l.dot(l)*n.dot(n)+r.dot(r)*m.dot(m)
                     - 2*mul(star(m), n).dot(mul(star(l), r)))


def gram(f):
    """Distribute the abcd coefficient equally between the three matchings."""
    products = [x*y for x, y in itertools.combinations((a, b, c, d), 2)]
    poly = sp.Poly(f, a, b, c, d)
    q = sp.zeros(6)
    for i, x in enumerate(products):
        for j, y in enumerate(products):
            scale = 1 if i == j else 6 if x*y == a*b*c*d else 2
            q[i, j] = poly.coeff_monomial(x*y)/scale
    z = sp.Matrix(products)
    assert sp.expand(f - z.dot(q*z)) == 0
    return q


def scan():
    """A reduced exact version of the search through integer/half-integer rows."""
    found = []
    for s, t, u in itertools.product((-1, 1), repeat=3):
        p = (ONE + s*I + t*J + u*K) / 2
        for direction in (I, J, K, -I, -J, -K):
            q = gram(determinant(p, direction))
            if q.is_positive_definite:
                found.append((p, direction))
                print('positive Gram matrix for', tuple(p), tuple(direction))
    assert any(p == P and direction == -I for p, direction in found)
    print(len(found), 'successful Gram tests out of 48')


def prove():
    """Verify the elimination identity and independence in all four exceptions."""
    f = determinant(P, -I)
    q = gram(f)
    z = [a*b, a*c, a*d, b*c, b*d, c*d]
    certificate = (2*sum(v**2 for v in z) + 3*sum(z)**2
                   + (a*b-c*d)**2 + (a*c-b*d)**2 + (a*d-b*c)**2)
    assert sp.expand(6*f - certificate) == 0
    l, r, m, n = equations(P, -I)
    s = mul(mul(m, star(l)), r) - l.dot(l)*n
    assert sp.expand(6*s.dot(s) - l.dot(l)*certificate) == 0
    cases = (
        (mul(P-ONE, J), K, mul(I, P)),
        (mul(ONE-P, I), mul(P, K), I),
        (I, -mul(P, J), mul(I, ONE-P)),
        (-mul(I, P), J, -mul(K, ONE-P)))
    for columns in cases:
        assert sp.Matrix.hstack(*columns).rank() == 3
    print('Quartic identity and four exceptional cases verified.')
    print('Gram eigenvalue multiplicities', q.eigenvals())


def matrices():
    basis = [sp.eye(8)[:, k] for k in range(8)]

    def rows(z):
        x, y = z[:4, :], z[4:, :]
        return x, y, x+y, x+mul(P, y)

    outputs = [sp.zeros(8) for _ in range(12)]
    for i, u in enumerate(basis):
        for j, v in enumerate(basis):
            for k, (r, x, y) in enumerate(zip(axes, rows(u), rows(v))):
                z = mul(mul(star(x), r), y) + mul(mul(star(y), r), x)
                assert z[0] == 0
                for coord in range(3):
                    outputs[3*k+coord][i, j] = z[1+coord]
    assert all(m == m.T for m in outputs)
    assert set.union(*(set(m) for m in outputs)) == {-2, -1, 0, 1, 2}
    return {'A': [[[int(z) for z in row] for row in m.tolist()] for m in outputs]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scan', action='store_true')
    parser.add_argument('--write', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.scan:
        scan()
    prove()
    data = matrices()
    if args.write:
        args.write.write_text(json.dumps(data) + '\n')
    if args.check:
        assert data == json.loads(args.check.read_text())
    print('Verified 12 symmetric integer matrices with maximum entry magnitude 2.')


if __name__ == '__main__':
    main()

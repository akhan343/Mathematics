"""Independent checks of the arithmetic, without treating small meshes as complete."""
import itertools
import unittest
from fractions import Fraction as Q
from math import factorial

import arithmetic as a


def det(x):
    if not x:
        return Q(1)
    return sum((-1)**j * f * det([row[:j]+row[j+1:] for row in x[1:]])
               for j, f in enumerate(x[0]))


def unscaled(d, k, y):
    rows = list(itertools.permutations(range(d), k))
    return (sum(z*z for z in y)-1)**2 + sum(
        det([[y[i*d+j] for j in J] for i in I])**2 for I in rows for J in rows)


class Tests(unittest.TestCase):
    def test_boundary(self):
        self.assertEqual(a.count(2, 1), 4)
        self.assertEqual(a.count(5, 2), 24)
        self.assertEqual(a.count(7, 3), 48)
        self.assertEqual(a.caps(2, 1, 4), (10, 89))
        self.assertEqual(a.caps(4, 1, 11), (10, 17**2+11*256+(24*6)**2))
        self.assertEqual(a.step(2, 3), (10, 3+24*10**4))

    def test_words(self):
        for d in range(4):
            self.assertEqual(set(a.words(d, 2)), set(itertools.product(range(-2, 3), repeat=d)))

    def test_ordered(self):
        for d, r in [(1, 0), (2, 1), (3, 1), (4, 1)]:
            for N in [1, 3]:
                w = [i%(2*N+1)-N for i in range(d*d)]
                w[0] = 1
                v = [Q(i, N) for i in w]
                self.assertEqual(unscaled(d, 2*r+1, v),
                                 Q(a.cost_num(d, r, N, w), N**max(4, 4*r+2)))

    def test_all_small_graphs(self):
        # Check the integer itself by enumerating covers directly.
        for n, t in [(0, 0), (0, 1), (3, 0), (3, 3), (4, 3)]:
            U, V = range(n), range(t)
            for code in range(2**(n*t)):
                def hit(i, j):
                    return (code >> (i*t+j)) & 1
                width, z, k = a.sieve(U, V, hit)
                w, best = 0, None
                for s in range(n+1):
                    for C in itertools.combinations(U, s):
                        if all(any(hit(i, j) for i in C) for j in V):
                            w += 1 << (width*s)
                            if best is None:
                                best = s
                self.assertEqual((z, k), (w, best))

    def test_small_row(self):
        # This tiny dimension is an executable sanity test outside the challenge domain.
        S = 2
        N = a.mesh(1, 0, 0, S)
        self.assertTrue(a.test_row(1, 0, S, N, []))
        N = a.mesh(1, 1, 1, S)
        self.assertTrue(a.test_row(1, 1, S, N, [[N]]))
        self.assertFalse(a.test_row(1, 1, S, N, [[0]]))
        with self.assertRaises(ValueError):
            a.test_row(1, 1, S, 1, [[1]])


if __name__ == '__main__':
    unittest.main(verbosity=2)

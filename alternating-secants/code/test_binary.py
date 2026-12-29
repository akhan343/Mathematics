"""Small exact arithmetic and negative tests for the binary replay."""
import unittest
from binary_check import rank_minor, decode, expand, integers, unpack


class Binary(unittest.TestCase):
    def test_parsing(self):
        self.assertEqual(integers('[0xf,0x0,0x1]'), [15, 0, 1])
        self.assertEqual(unpack(0o325, 3), (5, 2, 3))
        with self.assertRaises(ValueError):
            integers('[0x1,]')

    def test_wedge(self):
        # (e0+e1) ∧ (e1+e2) has precisely three terms.
        u = decode(0x0201 + (0x0302 << 24), 3)
        self.assertEqual(expand(3, u), {3, 5, 6})
        v = decode(0x0201 + (0x0201 << 24), 3)
        self.assertEqual(expand(3, v), set())
        with self.assertRaises(ValueError):
            decode(4, 3)

    def test_independence(self):
        identity = 1 + (2 << 24) + (3 << 48)
        swap = 1 + (3 << 24) + (2 << 48)
        self.assertEqual(rank_minor(2, 3, [[3, 6], [3]], [identity, swap]), [3, 6, 5])
        with self.assertRaises(ValueError):
            rank_minor(2, 3, [[3, 6], [3]], [identity, identity])
        with self.assertRaises(ValueError):
            rank_minor(2, 3, [[7]], [identity])


if __name__ == '__main__':
    unittest.main()

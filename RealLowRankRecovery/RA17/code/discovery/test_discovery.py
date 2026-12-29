import unittest
import verify
import gram
import eliminate


class DiscoveryTests(unittest.TestCase):

    def test_interpolation(self):
        self.assertEqual(len(set(verify.simplex(5, 6))), 210)
        doc = verify.load("gram.json")
        self.assertEqual(gram.generate(), doc)
        eps, gap = verify.check_gram(doc)
        self.assertGreater(eps, 2)
        self.assertGreaterEqual(gap, 0)

    def test_reduced_cad(self):
        _, (a,b), _, cells = eliminate.replay()
        self.assertEqual([i for i,v in enumerate(cells) if -1 not in v], [0,1])
        self.assertTrue(eliminate.feasible(a))
        self.assertFalse(eliminate.feasible(b))
        eps, gap = verify.check_gram(verify.load("gram.json"))
        self.assertTrue(eliminate.feasible(eps))
        self.assertFalse(eliminate.feasible(eps+gap))

    def test_indefinite(self):
        doc = verify.load("gram.json")
        doc["P"][2] = "-1"
        with self.assertRaisesRegex(ValueError, "negative diagonal"):
            verify.check_gram(doc)

    def test_exaggerated(self):
        doc = verify.load("gram.json")
        doc["epsilon"] = "3"
        with self.assertRaisesRegex(ValueError, "interpolation"):
            verify.check_gram(doc)

    def test_diagonal(self):
        for r in (1,2):
            self.assertEqual(verify.rank(verify.check_failed_diagonal(r)), 2*r)

    def test_contractions(self):
        for r in (1,2):
            self.assertLess(max(verify.check_rounded(verify.load(f"attempt-{r}.json"),r)), 1)

    def test_corrupted_box(self):
        doc = verify.load("attempt-1.json")
        doc["point"][0] += 10**34
        with self.assertRaisesRegex(ValueError, "box inclusion"):
            verify.check_rounded(doc,1)

    def test_zero_inverse(self):
        doc = verify.load("attempt-2.json")
        doc["inverse"] = [[0]*21 for _ in range(21)]
        with self.assertRaisesRegex(ValueError, "contraction|inclusion"):
            verify.check_rounded(doc,2)


if __name__ == "__main__":
    unittest.main()

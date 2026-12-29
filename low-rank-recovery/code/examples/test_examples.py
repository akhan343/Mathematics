from copy import deepcopy
import json
from pathlib import Path
import unittest

from construct import generate
from verify import verify, rank, minors, decode, six

HERE = Path(__file__).resolve().parent


class Examples(unittest.TestCase):
    def test_committed_examples(self):
        for filename, kind, d, r, m in [
            ("four", "lift", 4, 1, 11), ("six", "six", 6, 1, 19),
            ("eight", "clifford", 8, 3, 56), ("twelve", "lift", 12, 5, 139),
            ("sixteen", "clifford", 16, 7, 247)
        ]:
            generated = generate(kind, d, r)
            self.assertEqual(generated, json.loads((HERE/(filename+".json")).read_text()))
            self.assertEqual(verify(generated), (d,r,m,d*d-m))

    def test_diagonal(self):
        for d in range(2,13):
            for r in range(1,d//2+1):
                self.assertEqual(verify(generate("diagonal",d,r)),
                                 (d,r,4*r*(d-r),(d-2*r)**2))

    def test_clifford(self):
        for d,k in [(3,1),(6,2),(12,4),(24,8),(32,10),(64,12),(128,16)]:
            self.assertEqual(verify(generate("clifford",d,1)),(d,1,d*d-k,k))

    def test_more_lifts(self):
        self.assertEqual(verify(generate("lift",20,9)), (20,9,395,5))
        self.assertEqual(verify(generate("lift",28,13)), (28,13,779,5))

    def test_rejections(self):
        four = generate("lift",4,1)
        for field in ["basis","measurements","sos4"]:
            fake = deepcopy(four)
            fake[field].pop()
            with self.assertRaises(ValueError):
                verify(fake)
        four["sos4"][0][0] = -1
        with self.assertRaises(ValueError):
            verify(four)
        B = list(decode(generate("six",6,1)["basis"],6))
        for i in range(len(B)):
            bad = deepcopy(B)
            bad[i][0] = bad[i].get(0,0)+1
            with self.assertRaises(ValueError):
                six(bad)

    def test_minor_generator(self):
        B = [{0:1,3:1}, {0:1,3:-1}, {1:1,2:1}]
        self.assertEqual(rank(B),3)
        _,_,p = next(minors(B,2,2))
        self.assertEqual(p, {(0,0):1, (1,1):-1, (2,2):-1, (0,1):0})


if __name__ == "__main__":
    unittest.main()

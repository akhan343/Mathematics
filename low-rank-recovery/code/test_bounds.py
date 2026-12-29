#!/usr/bin/env python3
"""Exact regression and cross-checks, runnable with python3 code/test_bounds.py."""
import csv
from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import unittest

from bounds import (all_pairs, bounds, corank_three_checks, degree, degree_v2,
                    index_exponent, new_upper_candidates, nu,
                    odd_degree, odd_schur_max, rectangular_bound, rho,
                    schur_valuation, yw_even_corank)


def weyl(d, lam):
    """Independent Weyl dimension formula, without hook lengths."""
    xs = [x + d-i-1 for i,x in enumerate((*lam,*([0]*(d-len(lam)))))]
    top = prod(xs[i]-xs[j] for i,j in combinations(range(d),2))
    bottom = prod(j-i for i,j in combinations(range(d),2))
    q,r = divmod(top,bottom)
    if r:
        raise ArithmeticError("non-integral Weyl dimension")
    return q


class BoundsTests(unittest.TestCase):
    def test_domains(self):
        for pair in ((1,1),(6,0),(7,4),(3,True),(6,1.0)):
            with self.assertRaises(ValueError):
                bounds(*pair)

    def test_product_and_parity(self):
        for d in range(1,33):
            for c in range(1,d+1):
                top = prod(d+j-i for i in range(c) for j in range(c))
                bottom = prod(c+j-i for i in range(c) for j in range(c))
                n = degree(d,c)
                self.assertEqual(n*bottom,top)
                self.assertEqual(nu(n),degree_v2(d,c))
                self.assertEqual(n%2,odd_degree(d,c))
                self.assertEqual(degree_v2(2*d,2*c),2*nu(n))
                if c%2 == 0:
                    yw_even_corank(d,c)

    def test_every_schur_partition_through_11(self):
        for d in range(1,12):
            for k in range(d+1):
                best = -1
                for rows in combinations(range(d),k):
                    lam = tuple(a-i for i,a in reversed(list(enumerate(rows))))
                    value = weyl(d,lam)
                    self.assertEqual(schur_valuation(d,lam),nu(value))
                    if value%2:
                        best = max(best,sum(lam))
                self.assertEqual(sum(odd_schur_max(d,k)),best,(d,k))

    def test_index_binary_identity(self):
        for n in range(2,65):
            for r in range(1,n):
                s = n-r
                self.assertEqual(index_exponent(n,r),2*r*s-degree_v2(n,s))

    def test_known_cases(self):
        for d,r,m in [(2,1,4),(3,1,8),(4,1,11),(6,1,19),(8,3,56),(10,1,35),
                      (10,3,83),(12,5,139),(16,7,247),(18,1,67),(20,9,395),
                      (22,7,419),(22,9,467),(24,11,568),(26,11,659),(28,13,779)]:
            z = bounds(d,r)
            self.assertEqual((z["lower"],z["upper"]),(m,m))
        for d,r,L,U in [(7,1,19,24),(7,2,32,40),(32,15,1012,1014),(64,31,4083,4084)]:
            z = bounds(d,r)
            self.assertEqual((z["lower"],z["upper"]),(L,U))
        self.assertEqual([rho(2**a) for a in range(9)],[1,2,4,8,9,10,12,16,17])
        self.assertEqual(rectangular_bound(7,3),33)
        self.assertEqual(bounds(7,2)["lower_with_R"],33)

    def test_archive_comparison_counts(self):
        rows = all_pairs(32)
        self.assertEqual(len(rows),256)
        self.assertEqual(sum(x["exact"] for x in rows),79)
        self.assertEqual(sum(x["lower_with_R"] > x["lower"] for x in rows),9)

    def test_upper_rules(self):
        for d in range(2,257):
            candidates = new_upper_candidates(d,1)
            if d-1 in {1,2,4,8,16,32,64,128}:
                self.assertNotIn("SB",candidates)
            else:
                self.assertEqual(candidates["SB"],4*d-5)
        self.assertEqual(new_upper_candidates(7,1),{"SB":23,"S7":23})
        self.assertEqual(new_upper_candidates(7,2),{"S7":39})
        self.assertEqual(new_upper_candidates(12,5),{"SB-b":139})
        self.assertEqual(new_upper_candidates(20,9),{"SB-b":395,"SB-f":395})
        self.assertEqual(new_upper_candidates(39,18),{"S7-b":1511})
        # The design order is sufficient in all three cases, but only
        # the last order passes the additional reflection hypothesis.
        self.assertEqual(new_upper_candidates(25,11),{})
        self.assertEqual(new_upper_candidates(57,27),{})
        self.assertEqual(new_upper_candidates(89,43),{"S7-f":7911})

    def test_combined_table(self):
        rows = all_pairs(32)
        improved = {(x["d"],x["r"]) for x in rows if x["upper_SB_S7"] < x["upper"]}
        self.assertEqual(improved,{(d,1) for d in (7,11,13,15,19,21,23,25,27,29,31)}
                         | {(7,2)})
        self.assertEqual(sum(x["upper_SB_S7"]-x["lower_with_R"] < x["gap"]
                             for x in rows),20)
        extra = {(x["d"],x["r"]) for x in rows if x["upper_with_new"] < x["upper_SB_S7"]}
        self.assertEqual(extra,{(9,3),(15,6),(17,7),(23,10),(25,11)})
        self.assertEqual(sum(x["gap_with_new"] < x["gap"] for x in rows),25)
        self.assertEqual(sum(x["exact_with_new"] for x in rows),79)
        for x in rows:
            self.assertEqual(x["exact"],x["exact_with_new"])
            self.assertEqual(x["gap_with_new"],x["upper_with_new"]-x["lower_with_R"])
            if x["c"] == 3 or x["r"] == 1:
                self.assertEqual(x["upper_with_new"] < x["complex"],
                                 x["v2"] != "" and x["v2"] > 0)

    def test_c3_boundary_check_independent_row_orders(self):
        # Work with bit masks and try every permutation of the four or
        # five rows. Each new pivot must expose a previously unused column.
        def largest(masks, removed):
            best = 0
            for order in permutations(masks):
                seen = removed
                count = 0
                for row in order:
                    if row & ~seen:
                        count += 1
                        seen |= row
                best = max(best,count)
            return best

        cases = corank_three_checks()
        self.assertEqual(sum(w==7 for w,*_ in cases),45)
        self.assertEqual(sum(w==8 for w,*_ in cases),34)
        self.assertEqual(len(set(cases)),79)
        for w,bands,holes,target,losses in cases:
            self.assertEqual(target,sum(4 if s==1 else 2 for s in bands)-1)
            if w==7:
                self.assertEqual(set(holes),{(6-i,6-j) for i,j in holes})
            B = [sum(1 << j for j in range(w)
                     if abs(i-j) in bands and (i,j) not in holes) for i in range(4)]
            self.assertEqual(len(losses),15)
            for T,loss in losses:
                masks = B[:w-4] + [sum(1 << i for i in T)]
                rank_sum = sum(b.bit_count()-(w-3)+largest(masks,b) for b in B)
                cost = len(holes) if w==7 else 2*len(holes)
                self.assertEqual(loss,rank_sum+1-len(T)+cost)

    def test_generated_csv(self):
        with (Path(__file__).resolve().parents[1]/"research"/"bounds.csv").open(
                encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream))
        self.assertTrue(rows)
        self.assertEqual(rows,[{k:str(v) for k,v in z.items()}
                               for z in all_pairs(int(rows[-1]["d"]))])
        # Check the entire original 17-column, 256-pair reference table.
        if int(rows[-1]["d"]) >= 32:
            fields = tuple(rows[0])[:17]
            prefix = [",".join(fields), *(",".join(row[k] for k in fields)
                                         for row in rows[:256])]
            digest = sha256(("\n".join(prefix)+"\n").encode()).hexdigest()
            self.assertEqual(digest,"6f1cf3fdbc9ee0be3855d900750f07b6c53550e9635716e4b456b1982294d271")


if __name__ == "__main__":
    unittest.main()

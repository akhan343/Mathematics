"""Optional proposal search for rank-one angular certificates at ten contacts.

Run with NumPy and SciPy installed, giving a representative number.
Use --extra to search the additional two ten-contact patterns.
Retain the recorded subdivision, candidate direction and vertex ordering.
Recover signs and product multipliers from sampled or interpolated tests.
The independent exact checks are plucker2ten.py and plucker2tenextra.py.
"""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2eleven_find import matrix, matrix_lp, proposals
from plucker2ten import catalog, cell_parts, verify


def search(index, extra=False):
    if extra:
        from plucker2tenextra import catalog as charts
    else:
        charts = catalog
    case = next(c for j, c in enumerate(charts()) if j == index)
    b, d, holes, A, vs, _ = case
    path = Path(__file__).with_name("plucker2tenextra.txt" if extra else "plucker2ten.txt")
    guide = literal_eval(path.read_text().splitlines()[index])
    np.random.seed(17731 + index)
    if guide[0] == "auto":
        return guide, verify(case, guide, Counter())

    def candidates(v, rule):
        tag = rule[0]
        if tag == "grad":
            for exponent in range(6, 13):
                yield ("grad", rule[1], 2**exponent, rule[3])
            return
        if tag == "order":
            for limit in (12, 18):
                pairs, coeff, _ = matrix(A, v, rule[1], lim=limit, J=35)
                _, terms = matrix_lp(pairs, coeff)
                if terms is not None:
                    yield ("order", rule[1], tuple((a, k, str(q)) for a, k, q in terms))
            return
        if tag == "p":
            yield ("p",)
        yield from proposals(v, A)

    def recover(v, rule):
        if rule[0] == "split":
            _, (i, j), left, right = rule
            middle = tuple((x+y)/2 for x, y in zip(v[i], v[j]))

            def child(k):
                return tuple(middle if a == k else u for a, u in enumerate(v))

            return ("split", (i,j), recover(child(i), left), recover(child(j), right))
        for trial in candidates(v, rule):
            try:
                verify((b, d, holes, A, v, ()), ("tree", trial), Counter())
            except ArithmeticError:
                continue
            return trial
        # A particular random or linear-programming run may miss a certificate.
        print("No proposal accepted on one piece, checking archived terms.")
        return rule

    test = ("tree",) + tuple(recover(v, r) for v, r in zip(cell_parts(vs), guide[1:]))
    return test, verify(case, test, Counter())


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("index", type=int, nargs="?", default=30)
    parser.add_argument("--extra", action="store_true")
    args = parser.parse_args()
    print(search(args.index, args.extra))

"""Sign reduction for a rank-one contact at a mass minimum.

Run python3 -IB experiments/dualstress_ranks.py. Python 3.10 or newer.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dualstress_neighbors import (
    assignments, edge_positive, labels, oriented, pairs, parity, signable, triples
)


s = (0, 1, 2)
x = (3, 4, 5)
matches = [(i, i+3) for i in s]
doubles = [tuple(j for j in s if j != i) + (i+3,) for i in s]
singles = {(i, j): (i,) + tuple(k for k in x if k != j+3) for i in s for j in s}


def match_sign(i, value):
    def entry(k):
        t = matches[i] + (k,)
        rest = tuple(j for j in labels if j not in t)
        return (parity(value & oriented(t)) ^ parity(value & oriented(rest)) ^
                (sum(a > b for a, b in combinations(t+rest, 2)) % 2) ^ (k in x))

    return len({entry(k) for k in labels if k not in matches[i]}) == 1


def required(b, remaining):
    for p in pairs:
        for side in (0, 1):
            def contains(t):
                return all((i in t) != side for i in p)

            if any(map(contains, remaining)):
                continue
            if all(not contains(doubles[i]) or any(j in matches[i] for j in p)
                   for i in range(b)):
                yield p
                break


def main():
    table = [(frozenset(t for t in triples if not signable(t, v)),
              frozenset(p for p in pairs if edge_positive(p, v)),
              tuple(match_sign(i, v) for i in s)) for v in assignments()]
    if len(table) != 372:
        raise ArithmeticError("assignment count")
    survivors = Counter()
    nonsignable = Counter()
    for b in range(3):
        mandatory = (s, *doubles[:b])
        for k in range(8-b, 11):
            for rest in combinations((*singles.values(), x), k):
                need = set(required(b, rest))
                good = sum(all(fixed[:b]) and need <= strict and
                           set(mandatory+rest) <= allowed
                           for allowed, strict, fixed in table)
                if not good:
                    continue
                m = len(mandatory) + len(rest)
                survivors[m, b] += 1
                nonsignable[m, b] += good
                if b == 1:
                    if m != 9 or x not in rest or sum(0 in t for t in rest) != 2:
                        raise ArithmeticError("single-match pattern")
                elif b == 2:
                    if ({key for key, v in singles.items() if v in rest} !=
                            {(i, j) for i in s for j in s if i != j}):
                        raise ArithmeticError("two-match pattern")
                else:
                    raise ArithmeticError("unmatched pattern")
    print("Contact count, matches, labelled families, family-sign pairs")
    for key in sorted(survivors):
        print(*key, survivors[key], nonsignable[key])
    if survivors != {(9, 1): 6, (9, 2): 1, (10, 2): 1} or (
            nonsignable != {(9, 1): 6, (9, 2): 4, (10, 2): 3}):
        raise ArithmeticError("enumeration counts")


if __name__ == "__main__":
    main()

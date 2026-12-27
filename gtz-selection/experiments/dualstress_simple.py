"""Exact check of the four balanced eight-contact patterns with a joint pair.

Run python3 -IB experiments/dualstress_simple.py.  Uses the elementary
integer sign routines from dualstress_neighbors.py.  Python 3.10 or newer.
"""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from dualstress_neighbors import (
    assignments, edge_positive, labels, oriented, parity, signable, triples
)


repeats = ((0, 1, 2), (0, 1, 3))
forbidden = ((0, 1, 4), (0, 1, 5), (0, 2, 3), (1, 2, 3))
middle = (2, 3)
support = (0, 1, 4, 5)
outer = ((0, 1), (4, 5))
candidates = tuple(t for t in triples if t not in repeats + forbidden)


def relabel(rest, dual, bits):
    def apply(t):
        if dual:
            t = tuple(5 - i for i in labels if i not in t)
        return tuple(sorted(i ^ bits[i // 2] for i in t))

    return tuple(sorted(map(apply, rest)))


def complement(t):
    return tuple(i for i in labels if i not in t)


def patterns():
    for rest in combinations(candidates, 6):
        if not any(2 in t and 3 in t for t in rest):
            continue
        if all(sum(i in t for t in repeats + rest) == 4 for i in labels):
            yield rest


def free_pairs(rest):
    for side, (i, j) in enumerate(outer):
        for e, k in product((i, j), middle):
            if all(not (e in t and k in t) if not side else
                   (e in t or k in t) for t in rest):
                yield tuple(sorted((e, k)))


def positive_replacement(rest, s):
    for i, m, k in product(outer[0], outer[1], middle):
        if tuple(sorted((1 - i, k, m))) not in rest:
            continue
        base = (0, 1, k)
        new = base[:i] + (m,) + base[i + 1:]
        expression = (oriented(base) ^ oriented(new) ^
                      oriented((2, 3, i)) ^ oriented((2, 3, m)))
        if parity(s & expression):
            return False
    return True


def compatible(s):
    def sign(i):
        t = (2, 3, i)
        return (parity(s & oriented(t)) ^ parity(s & oriented(complement(t))) ^
                (sum(a > b for a in t for b in complement(t)) % 2) ^ (i >= 4))
    return len(set(map(sign, support))) == 1


def word(t):
    return "".join(map(str, t))


def main():
    seen = set()
    expected = [
        ("034 045 125 135 234 245", "02 35", (120, 22, 0, 0)),
        ("035 045 124 135 234 245", "02 25 34", (60, 8, 0, 0)),
        ("035 045 124 145 234 235", "02 13 25 34", (30, 8, 0, 0)),
        ("035 045 125 134 234 245", "02 35", (120, 22, 1, 0)),
    ]
    signs = list(assignments())
    if len(signs) != 372:
        raise ArithmeticError("unexpected number of uniform sign assignments")
    observed = []
    for block, pairs, counts in expected:
        rest = tuple(tuple(map(int, t)) for t in block.split())
        orbit = {relabel(rest, dual, b) for dual in (0, 1)
                 for b in product((0, 1), repeat=3)}
        if seen & orbit:
            raise ArithmeticError("overlapping orbits")
        seen.update(orbit)
        free = tuple(sorted(free_pairs(rest)))
        stage1 = [s for s in signs if all(edge_positive(p, s) for p in free)]
        stage2 = [s for s in stage1 if compatible(s)]
        stage3 = [s for s in stage2 if not any(signable(t, s) for t in repeats + rest)]
        stage4 = [s for s in stage3 if positive_replacement(rest, s)]
        actual = tuple(map(len, (stage1, stage2, stage3, stage4)))
        computed_pairs = " ".join(map(word, free))
        print(block, "free pairs", computed_pairs, "counts", *actual)
        observed.append((block, computed_pairs, actual))
        if stage4:
            raise ArithmeticError("surviving sign assignment")
    if seen != set(patterns()) or observed != expected:
        raise ArithmeticError("coverage or sign counts")
    print(len(seen), "labelled patterns checked")


if __name__ == "__main__":
    main()

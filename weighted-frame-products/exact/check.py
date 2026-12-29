#!/usr/bin/env python3
"""Check the actual entries without the Paley identities or product theorem."""
from fractions import Fraction
from itertools import product
from math import lcm
import json
import sys


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def check(obj):
    rows = obj["rows"]
    n = len(rows)
    require(n == 2*obj["m"]*obj["q"] and n >= 4 and
            all(len(row) == n for row in rows), "size")
    squares = list(map(Fraction, obj["squares"]))
    require(len(squares) == 4 and min(squares[:3]) >= 0 and squares[3] == -1,
            "basis must be three real radicals and i")
    terms = {c: {int(k): Fraction(v) for k, v in z.items()}
             for c, z in obj["alphabet"].items()}
    require(all(len(c) == 1 and all(0 <= k < 16 for k in z)
                for c, z in terms.items()), "invalid alphabet")
    require(terms["."] == {}, "zero code")

    # This is equality in the quotient by the four square relations.
    # It suffices even if the radicals are algebraically dependent.
    def pair(c, d):
        value = [Fraction(0)]*16
        for a, x in terms[c].items():
            for b, y in terms[d].items():
                z = x*y*(-1 if b & 8 else 1)
                for i, sq in enumerate(squares):
                    if a & b & (1 << i):
                        z *= sq
                value[a ^ b] += z
        return value

    used = set("".join(rows))
    mult = {(c, d): pair(c, d) for c, d in product(used, repeat=2)}
    for c in used-{"."}:
        require(mult[c, c] == [1]+[0]*15, "non-unit phase")
    adj = {(c, d) for c, d in mult if
           terms[c] == {k: (-v if k & 8 else v) for k, v in terms[d].items()}}
    for i, row in enumerate(rows):
        for j, c in enumerate(row):
            require((c == ".") == (i == j), "diagonal or support")
            require((c, rows[j][i]) in adj, "adjoint")
    # The squared row norm is now n-1. Group columns by the pair of
    # symbols in two rows and count intersections with integer bit sets.
    den = lcm(*(x.denominator for value in mult.values() for x in value))
    table = {cd: [(k, int(x*den)) for k, x in enumerate(z) if x]
             for cd, z in mult.items()}
    masks = []
    for row in rows:
        bits = {}
        for k, c in enumerate(row):
            if c != ".":
                bits[c] = bits.get(c, 0) | 1 << k
        masks.append(list(bits.items()))
    for i, r in enumerate(masks):
        for j in range(i):
            total = [0]*16
            for c, a in r:
                for e, b in masks[j]:
                    count = (a & b).bit_count()
                    if count:
                        for k, x in table[c, e]:
                            total[k] += count*x
            require(not any(total), f"row product at {i},{j}")
    print(f"d={n//2} order={n} symbols={len(used)} row pairs={n*(n-1)//2} exact OK")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        with open(name) as f:
            check(json.load(f))

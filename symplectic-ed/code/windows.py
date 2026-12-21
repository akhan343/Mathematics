"""Exact rank increments over Q(U) for the SP03.Window stopping test.

Each coefficient lives in Z[U]. Only nonzero polynomial factors are
cancelled, so elimination preserves row spans over the fraction field.
Large degrees and large ranks may exhaust memory. No numeric substitution.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from resource import getrusage, RUSAGE_SELF
from time import perf_counter

from flint import fmpz_mpoly_ctx
import sympy as sp

from systems import mat, original


def equations(m):
    X, U = mat("x", 2 * m), mat("u", 2 * m)
    ctx = fmpz_mpoly_ctx.get(tuple(map(str, U)))

    def coefficient(v):
        return ctx.from_dict({e: int(a) for e, a in sp.Poly(v, *U).terms()})

    # The skew and symmetric halves span the rows of the square system
    # used in Lean, by adding and subtracting transposed entries over Q.
    return [
        {e: coefficient(c) for e, c in sp.Poly(f, *X).terms()}
        for f in original(U, X)
    ]


def order(e):
    return (sum(e), e)


def primitive(row):
    """Divide a nonzero row by its common polynomial factor."""
    a = next(iter(row.values()))
    for b in row.values():
        if a.is_one():
            return row
        a = a.gcd(b)
    if a.is_one():
        return row
    return {k: v // a for k, v in row.items()}


def insert(pivots, row):
    while row:
        k = max(row, key=order)
        if k not in pivots:
            pivots[k] = primitive(row)
            return
        pivot = pivots[k]
        a, b = pivot[k], row[k]
        g = a.gcd(b)
        a, b = a // g, b // g
        new = {}
        for e in row.keys() | pivot.keys():
            v = a * row.get(e, 0) - b * pivot.get(e, 0)
            if v:
                new[e] = v
        row = primitive(new) if len(new) > 1 else new


def sizes(n, h):
    return n * comb(n + h, h), comb(n + h + 2, h + 2)


def search(m, limit):
    n, system, pivots = (2 * m) ** 2, equations(m), {}
    prev = None
    for h in range(limit + 1):
        for indices in combinations_with_replacement(range(n), h):
            for f in system:
                row = {}
                for e, v in f.items():
                    y = list(e)
                    for i in indices:
                        y[i] += 1
                    row[tuple(y)] = v
                insert(pivots, row)
        # A linear combination containing a highest degree pivot cannot
        # have smaller total degree, as all leading columns are distinct.
        count = Counter(map(sum, pivots))
        scores, low = [], 0
        for d in range(h + 3):
            low += count[d]
            scores.append(comb(n + d, d) - low)
        print("h", h, "shape", sizes(n, h), "rank", len(pivots), "gains", scores,
              flush=True)
        if prev is not None:
            for d in range(len(prev) - 1):
                if prev[d + 1] == scores[d]:
                    print("stop m", m, "d", d, "h", h - 1, "degree", scores[d])
                    return scores[d]
        prev = scores
    raise RuntimeError("no matching increments within the selected limit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--m", type=int, default=1)
    parser.add_argument("--limit", type=int, default=5,
                        help="maximum degree of equation multipliers")
    parser.add_argument("--sizes", action="store_true", help="print matrix dimensions only")
    args = parser.parse_args()
    if args.m < 1 or args.limit < 0:
        parser.error("use positive m and a nonnegative multiplier limit")
    if args.sizes:
        for h in range(args.limit + 1):
            print("m", args.m, "h", h, "shape", sizes(4 * args.m**2, h))
        return
    start = perf_counter()
    degree = search(args.m, args.limit)
    if args.m == 1 and degree != 4:
        raise RuntimeError("rank-one regression failed")
    print("seconds", round(perf_counter() - start, 3),
          "maxrss", getrusage(RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

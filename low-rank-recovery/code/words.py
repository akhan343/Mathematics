#!/usr/bin/env python3
"""Reproduce the corank-three word table from lean/RA17/C3/Words.lean.

Run python3 -B code/words.py [--limit 129]. Only the standard library is used.
Search constructs the 7-, 8- and 9-letter pairs. Verification checks their
permutation and transition conditions independently, including the three
possible joins into the eight-letter pair. A finite regression then computes
the actual projection losses up to --limit. The proof for unbounded lengths
is by concatenation in Lean.
"""
from argparse import ArgumentParser
from itertools import combinations, permutations

WEIGHTS = (0, 1, 2, 4)
MIXED = ((1, 2), (1, 4), (1, 2, 4))
EVEN = ((4,), (2, 4))


def candidates(n, support):
    """Extend a mixed pair one column at a time in a fixed search order."""
    def priority(letters):
        # Preserve the discovery run's tie break on small sets, independently
        # of how the Python interpreter iterates over a set of integers.
        if len(letters) < 5:
            return sorted(letters, key=lambda j: (j % 8, j))
        return sorted(letters)

    def extend(rows, cols, free_rows, free_cols):
        if not free_rows:
            yield rows, cols
            return
        for r in priority(free_rows):
            if cols and abs(cols[-1] - r) not in support:
                continue
            for c in priority(free_cols):
                if abs(r - c) not in support:
                    continue
                if rows and len(support) == 3 and abs(rows[-1] - c) not in support:
                    continue
                yield from extend(rows + (r,), cols + (c,), free_rows - {r}, free_cols - {c})

    yield from extend((), (), set(range(n)), set(range(n)))


def mixed_blocks(support):
    def compatible(left, right):
        n = len(left[0])
        return (abs(left[1][-1] - n - right[0][0]) in support and
                (len(support) == 2 or abs(left[0][-1] - n - right[1][0]) in support))

    for repeat in candidates(8, support):
        if not compatible(repeat, repeat):
            continue
        first = {n: next((p for p in candidates(n, support) if compatible(p, repeat)), None)
                 for n in (7, 9)}
        if all(first.values()):
            return {**first, 8: repeat}
    raise ValueError("No matching mixed blocks")


def even_block(support, n):
    rows = list(range(n))
    if support == (4,) and n == 7:
        # The letter 3 has no distance-four partner. Leave it until last.
        rows[3], rows[-1] = rows[-1], rows[3]
    required = n - int(support == (4,) and n % 2 != 0)
    cols = next(c for c in permutations(range(n))
                if all(abs(rows[i] - c[i]) in support for i in range(required)))
    return tuple(rows), cols


def discover():
    table = {s: mixed_blocks(s) for s in MIXED}
    for s in EVEN:
        table[s] = {n: even_block(s, n) for n in (7, 8, 9)}
    return table


def check(condition, datum):
    if not condition:
        raise ValueError(f"Failed word check for {datum}")


def check_blocks(table):
    """Check the formulas proved by reduction in the Lean table."""
    for s in MIXED + EVEN:
        for n in (7, 8, 9):
            r, c = table[s][n]
            context = (s, n, r, c)
            check(sorted(r) == sorted(c) == list(range(n)), context)
            defects = int(s == (4,) and n != 8)
            for i in range(n - defects):
                check(abs(r[i] - c[i]) in s, context)
            if s in MIXED:
                u, v = table[s][8]
                check((u[0], v[0]) == (0, 1), context)
                row = r + (n + u[0],)
                col = c + (n + v[0],)
                for i in range(n):
                    check(abs(row[i + 1] - col[i]) in s, context)
                    if s == (1, 2, 4):
                        check(abs(row[i] - col[i + 1]) in s, context)


def orderings(table, d, s):
    if d < 7 or d % 8 not in (1, 7):
        raise ValueError("Order must be at least seven and congruent to 1 or 7 modulo 8")
    if s == (0, 2, 4):
        parity = tuple(sorted(range(d), key=lambda i: i % 2))
        return parity, parity
    if s not in table:
        return tuple(range(d)), tuple(range(d))
    first = 9 if d % 8 == 1 else 7
    lengths = [first] + [8] * ((d - first) // 8)
    if s in EVEN:
        lengths.reverse()
    rows, cols = [], []
    for n in lengths:
        r, c = table[s][n]
        shift = len(rows)
        rows.extend(x + shift for x in r)
        cols.extend(x + shift for x in c)
    return rows, cols


def loss(rows, cols, s):
    # No diagonal farther from the center can have more than d-3 entries.
    d = len(rows)
    total = 0
    for shift in range(-2, 3):
        active = sum(abs(rows[i] - cols[i + shift]) in s
                     for i in range(max(0, -shift), min(d, d - shift)))
        total += max(0, active - (d - 3))
    return total


def regression(table, limit):
    tested = 0
    for d in range(7, limit + 1):
        if d % 8 not in (1, 7):
            continue
        for size in range(1, 5):
            for s in combinations(WEIGHTS, size):
                r, c = orderings(table, d, s)
                check(sorted(r) == sorted(c) == list(range(d)), (d, s))
                required = 2 if s == (0,) else 2 * len(s) + 2 * (1 in s) - 1
                value = loss(r, c, s)
                check(value >= required, (d, s, value, required))
                tested += 1
    return tested


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=129)
    args = parser.parse_args()
    if args.limit < 7:
        parser.error("--limit must be at least 7")
    table = discover()
    check_blocks(table)
    for s in MIXED + EVEN:
        print("Distances", s)
        for n in (7, 8, 9):
            print(n, "/".join("".join(map(str, word)) for word in table[s][n]))
    print("Verified all blocks and joins.")
    print("Projection counts checked", regression(table, args.limit))


if __name__ == "__main__":
    main()

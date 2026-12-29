#!/usr/bin/env python3
"""Small exact orbit replay tests and a complete exterior power across panel boundaries."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
from subprocess import run
from time import perf_counter

if not __debug__:
    raise RuntimeError("Run without -O")
P = 251


def bareiss(matrix):
    """An integer determinant independent of the modular determinant in the verifier."""
    a = [list(row) for row in matrix]
    sign = previous = 1
    n = len(a)
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                t = a[k][k]*a[i][j]-a[i][k]*a[k][j]
                a[i][j], rem = divmod(t, previous)
                assert not rem
        previous = a[k][k]
    return sign*a[-1][-1] if n else 1


def flatten(rows):
    return [x for row in rows for x in row]


def transform(n, rng):
    while True:
        g = [[rng.randrange(P) for _ in range(n)] for _ in range(n)]
        if bareiss(g) % P:
            return g


def subset_mask(indices):
    return sum(1 << i for i in indices)


def random_minor(a, n, m, rng):
    # Sorting actual combinations checks the C++ unranking implementation.
    mask = sorted((subset_mask(t), t) for t in combinations(range(n), a))
    raw, columns = [], []
    for count in (m-1, 0, m+1):
        selection = rng.sample(mask, count)
        g = transform(n, rng)
        raw.extend([count, *(x for x, _ in selection), *flatten(g)])
        columns.extend((g, col) for _, col in selection)
    rows = rng.sample(range(len(mask)), m)
    cols = rng.sample(range(len(columns)), m)
    values = []
    for i in rows:
        row = mask[i][1]
        entries = []
        for j in cols:
            g, col = columns[j]
            entries.append(bareiss([[g[x][y] for y in col] for x in row]) % P)
        values.append(entries)
    det = bareiss(values) % P
    if not det:
        return random_minor(a, n, m, rng)
    return [a, n, 3, m, det, *raw, *rows, *cols]


def sparse_case(rng):
    # A tiny selection with large row indices triggers direct minor evaluation.
    a, n = 10, 26
    g = transform(n, rng)
    low, high = tuple(range(a)), tuple(range(n-a, n))
    rows = (high, low)
    cols = (tuple(range(1, a+1)), tuple(range(0, 2*a, 2)))
    values = [[bareiss([[g[x][y] for y in J] for x in I]) for J in cols] for I in rows]
    det = bareiss(values) % P
    if not det:
        return sparse_case(rng)
    return [a, n, 1, 2, det, 2, *map(subset_mask, cols), *flatten(g), comb(n, a)-1, 0, 0, 1]


def exterior(a, n, rng):
    # det(wedge^a G) = det(G)^C(n-1,a-1). Reverse the input masks,
    # undo the reversal in column selection, then swap the first two rows.
    mask = sorted(subset_mask(t) for t in combinations(range(n), a))
    m = len(mask)
    g = transform(n, rng)
    det = -pow(bareiss(g), comb(n-1, a-1), P) % P
    return [a, n, 1, m, det, m, *reversed(mask), *flatten(g),
            1, 0, *range(2, m), *reversed(range(m))]


def line(data):
    return " ".join(map(str, data))+"\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--benchmark", type=int, default=0, help="repeat a 1716 by 1716 exterior matrix")
    args = parser.parse_args()
    rng = Random(31)
    exe = args.executable.resolve()
    tiny = [2, 3, 1, 2, 6, 2, 3, 5, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 1, 0, 1]
    # Nonzero entries on the two selected coordinates are 2 and 3.
    cases = [tiny, [1, 1, 0, 0, 1], sparse_case(rng)]
    for a in range(1, 11):
        n = a+3
        cases.append(random_minor(a, n, min(8, comb(n, a)-1), rng))
    cases.append(exterior(5, 11, rng))
    input_text = "".join(map(line, cases))
    result = run([exe], input=input_text, capture_output=True, text=True)
    assert result.returncode == 0, result.stderr
    assert result.stdout == "".join("OK "+line(c[:5]) for c in cases)
    print("Passed", len(cases), "cases including integer Bareiss comparisons, sparse selection and order 462")

    def reject(data, reason):
        result = run([exe], input=line(data), capture_output=True, text=True)
        assert result.returncode != 0 and reason in result.stderr, (data, reason, result)

    changes = [
        (0, 11, "degree"), (1, 27, "dimension"), (2, -1, "block count"),
        (3, 4, "minor order"), (4, 0, "determinant"), (4, 245, "determinant is"),
        (5, 4, "block size"), (6, 8, "invalid mask"), (6, 1, "mask weight"),
        (7, 3, "duplicate block mask"), (8, 251, "matrix entry"),
        (12, 0, "singular transformation"), (18, 0, "duplicate row"),
        (18, 3, "row index"), (20, 0, "duplicate column"), (20, 2, "column index")
    ]
    for index, new, reason in changes:
        x = tiny[:]
        x[index] = new
        reject(x, reason)
    reject(tiny[:-1], "missing column index")
    reject(tiny+["junk"], "invalid exterior degree")
    reject([2, 3, 0, 1, 1], "insufficient columns")
    reject([1, 2, 1, 0, 1, 0, 0, 0, 0, 0], "singular transformation")
    print("Rejected", len(changes)+4, "malformed or false cases")
    if args.benchmark:
        big = exterior(6, 13, rng)
        data = line(big)*args.benchmark
        start = perf_counter()
        result = run([exe], input=data, capture_output=True, text=True)
        elapsed = perf_counter()-start
        assert result.returncode == 0, result.stderr
        assert result.stdout == ("OK "+line(big[:5]))*args.benchmark
        print(f"Order 1716, {args.benchmark} cases, {elapsed/args.benchmark:.4f} seconds per case")


if __name__ == "__main__":
    main()

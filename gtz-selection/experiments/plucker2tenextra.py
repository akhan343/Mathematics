"""Exact checks for two additional ten-contact rank-one patterns."""
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from math import lcm
from multiprocessing import Pool
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2ten import (worker, check, matrix_sets, construct, vertices,
                         vertex_key, similar)


def families():
    yield 2, 0, ((0, 1), (2, 2))
    yield 2, 1, ((0, 1), (1, 0), (2, 2))


def catalog(stats=None):
    if stats is None:
        stats = Counter()
    seen = {}
    for b, d, holes in families():
        stats["patterns"] += 1
        for R, m in matrix_sets(b, d, holes):
            for A, vs in construct(R, m, b, d, holes):
                stats["cells"] += 1
                image = vertices(A, vs)
                scale = lcm(*(x.denominator for v in image for x in v))
                grid = tuple(tuple(int(x*scale) for x in v) for v in image)
                key = scale, vertex_key(grid)
                bucket = seen.setdefault(key, [])
                if any(similar(grid, item) for item in bucket):
                    continue
                bucket.append(grid)
                stats[b, d] += 1
                yield b, d, holes, A, vs, image


def main():
    parser = ArgumentParser()
    parser.add_argument("-j", type=int, default=1, help="verification processes")
    args = parser.parse_args()
    path = Path(__file__).with_name("plucker2tenextra.txt")
    tests = [literal_eval(line) for line in path.read_text().splitlines()]
    stats = Counter()
    cases = list(catalog(stats))
    print("Enumeration", dict(stats), flush=True)
    check(len(cases) == len(tests) == 185, "representative count")
    jobs = [(j, case, test) for j, (case, test) in enumerate(zip(cases, tests))]
    totals = Counter()
    with Pool(args.j) as pool:
        for j, count, st in pool.imap_unordered(worker, jobs):
            totals.update(st)
            totals["terminals"] += count
    print("Checks", dict(totals))


if __name__ == "__main__":
    main()


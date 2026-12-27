"""Check rank-one angular certificates at ten contacts, using exact integers."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm
from multiprocessing import Pool
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2eleven import L, matrix_sets, construct, vertices, vertex_key, similar
from plucker2eleven_check import (check_test, check, forms, tangent, collect, add,
                                  cell_parts, transform, reordered, interp)


def families():
    """Select an orientation covered by pairs in each orbit."""
    for b in range(3):
        for d in (0, 1):
            c = 9 - b - d
            for holes in combinations(product(L, repeat=2), 9-c):
                if b == 2 and (2, 2) in holes:
                    continue
                dual = tuple(sorted((k, i) for i, k in holes))
                if not all(3-b+int(i < b) <= sum((i,k) not in side for k in L) <= min(c+d-3, 3-d)
                           for side in (holes, dual) for i in L):
                    continue
                images = [tuple(sorted((p[i], p[k]) for i,k in side))
                          for side in (holes, dual) for p in permutations(L)
                          if set(p[:b]) == set(range(b))]
                if min(images) != holes:
                    continue

                def covered(side):
                    return all((k < b and i != k) or
                               any((i, j) not in side for j in L if j != k)
                               for i, k in product(L, repeat=2)) and all(
                               d or any((i, k) not in side for i in L) for k in L)

                if not covered(holes):
                    check(covered(dual), "no orientation covers all pairs")
                    holes = dual
                yield b, d, holes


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


def verify(case, test, stats):
    # All certificates except the pure stationarity test use the
    # same components as at eleven contacts.
    if "grad" not in repr(test):
        return check_test(case, test, stats)

    b, d, holes, A, vs, _ = case
    n, gap, _ = forms(A)
    parts = list(cell_parts(vs))
    check(test[0] == "tree" and len(parts)+1 == len(test), "tree coverage")

    def piece(branch, v):
        if branch[0] == "split":
            _, (i, j), left, right = branch
            check(0 <= i < j < len(v), "edge")
            midpoint = tuple((x+y)/2 for x, y in zip(v[i], v[j]))

            def child(k):
                return tuple(midpoint if a == k else u for a, u in enumerate(v))

            stats["split"] += 1
            return piece(left, child(i)) + piece(right, child(j))
        if branch[0] != "grad":
            return check_test((b, d, holes, A, v, ()), branch, stats)
        _, h, p, order = branch
        check(type(p) is int and p > 0, "positive factor")
        check(sorted(order) == list(range(len(v))), "simplex order")
        m, deriv = tangent(A, h, d, holes)
        check(m == n, "scale")
        F = collect(add((p, gap), (1, deriv)), n)
        r, form = transform(F, n, v)
        q, g = reordered(r, form, order)
        count = interp(g, q)
        check(count >= 0, "stationary sign")
        stats["grad"] += 1
        return count

    return sum(piece(branch, v) for branch, v in zip(test[1:], parts))


def worker(task):
    j, case, test = task
    stats = Counter()
    try:
        total = verify(case, test, stats)
    except Exception as exc:
        raise ArithmeticError(("representative", j, exc)) from exc
    return j, total, stats


def main():
    parser = ArgumentParser()
    parser.add_argument("-j", type=int, default=1, help="verification processes")
    args = parser.parse_args()
    path = Path(__file__).with_name("plucker2ten.txt")
    tests = [literal_eval(line) for line in path.read_text().splitlines()]
    stats = Counter()
    cases = list(catalog(stats))
    print("Enumeration", dict(stats), flush=True)
    check(len(cases) == len(tests) == 1234, "representative count")
    jobs = [(j, case, test) for j, (case, test) in enumerate(zip(cases, tests))]
    totals = Counter()
    with Pool(args.j) as pool:
        for j, count, st in pool.imap_unordered(worker, jobs):
            totals.update(st)
            totals["terminals"] += count
    print("Checks", dict(totals))


if __name__ == "__main__":
    main()

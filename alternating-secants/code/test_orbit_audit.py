#!/usr/bin/env python3
"""Regression tests for recursive splitting checks, separate from C++ tests."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from orbit_audit import (State, check_shape, double_transfer, jobs, pair, required,
                         roots, split, triple_transfer, visit)


def reject(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError(f"unexpected acceptance of {fn.__name__} with {args}")


def walk(s, item):
    leaves, stats = set(), Counter()
    visit(s, item, leaves, stats)
    return leaves, stats


def check_records(folder, line):
    (folder/"minors.txt").write_text(line)
    key = (2, 3, ((3, 5),))
    return list(jobs(folder, [key]))


def main():
    assert len(list(required())) == 2830
    for n, p in [(18, 6), (19, 7), (31, 16)]:
        for fn in (double_transfer, triple_transfer):
            a, b = fn(p, n)
            check_shape(p, n, a)
            check_shape(n-p+1, n, b)
            t = 2 if fn == double_transfer else 3
            assert len(a)+len(b) == t*(p*(n+1-p)+1)

    # A paired-star transfer and its dual in the same step.
    z = State(4, 8, (0, 2, 2, 1), ())
    good = [0, 2, 0, 1, 1]
    left, right = split(z, [], good)
    assert left.counts == right.counts == (0, 0, 0, 1)
    assert left.weight() == right.weight() == 10
    leaves, stats = walk(z, [[], good, "bc", "bc"])
    assert not leaves and stats == {"prefix": 2, "split": 1}
    # Numerical reuse requires the same shape after duality.
    leaves, stats = walk(z, [[], good, "num", "direct"])
    assert len(leaves) == 1 and stats == {"numeric": 2, "split": 1}
    for tag in ("num", "fail", "direct"):
        assert walk(left, tag)[0] == leaves
    reject(walk, z, "success")
    reject(walk, z, [[], good, "bc"])
    for bad in ([1, 2, 0, 1, 1], [0, 1, 0, 1, 1], [0, 2, 1, 1, 1],
                [0, 2, 0, -1, 1], [0, 2, 0, 1, True]):
        reject(split, z, [], bad)

    s = State(3, 7, (0, 0, 0, 0), ((pair(3, 7), 1),))
    for i in range(7):
        u, v = split(s, [i], [0]*5)
        assert u.weight()+v.weight() == s.weight()
    for bad in ([], [-1], [7], [0, 1], [True]):
        reject(split, s, bad, [0]*5)
    reject(roots, 6, 19, 344, 1)
    reject(walk, State(2, 5, (2, 0, 0, 0), ()), "num")
    reject(walk, State(3, 7, (2, 0, 0, 0), ()), "bc")

    with TemporaryDirectory() as d:
        folder = Path(d)
        case = check_records(folder, "42 100 2 0\n")
        assert len(case) == 1 and case[0][1] == "OK 2 3 1 2 100\n"
        for bad in ("42 0 2 0", "42 100 0 0", "42 100 3 0", "-1 100 2 0",
                    "42 100 2", "42 100 2 0\nExtra"):
            reject(check_records, folder, bad)
    print("Orbit arithmetic regression tests passed.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check archive bookkeeping and summarize exact integer margins without replay."""
import csv
import hashlib
from fractions import Fraction
from replay import DATA, GROUPS, dimensions, cover
from reference import check

bounds = {}
restarts = {}
for name, (first, last) in GROUPS.items():
    expected = list(dimensions(first, last, name.startswith('s')))
    path = DATA/(name+'.txt')
    text = path.read_bytes()
    print(name, len(expected), hashlib.sha256(text).hexdigest())
    with path.with_suffix('.csv').open() as reports, path.with_suffix('.search.csv').open() as runs:
        report, run = csv.reader(reports), csv.reader(runs)
        next(report)
        next(run)
        for d, raw, row, metrics in zip(expected, text.splitlines(), report, run, strict=True):
            t, a, e = map(int, row)
            q, seed, steps = map(int, metrics[:3])
            f, *r = map(int, raw.split())
            check(d == t == q == f and len(r) == d-1+(d-1)//2 and d not in bounds)
            check(min(r) >= -(1 << 23) and max(r) <= (1 << 23)+1)
            check(0 <= 1024*a <= 2**36 and 0 <= 32*e < d*2**32)
            check((seed-d) % 100000 == 0 and steps > 0)
            bounds[d] = a, e
            restarts[d] = (seed-d)//100000

cover(bounds)
print('Total direct cases', len(bounds))
print('Noninitial seeds', sum(v > 0 for v in restarts.values()))
print('Max attempts', max(restarts.values())+1)
for end in [2048, 4096, 8192]:
    group = sorted(d for d in bounds if d <= end)
    a, d = max((bounds[d][0], d) for d in group)
    u, k = max((Fraction(bounds[k][1], k*2**32), k) for k in group)
    print(f'Up to {end} inclusive, {len(group)} direct cases')
    print(f'Max residual bound {a}/2^36 at d={d}')
    print(f'Max normalized Gram error {u} at d={k}')

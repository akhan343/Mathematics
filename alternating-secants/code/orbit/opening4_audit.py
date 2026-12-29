#!/usr/bin/env python3
"""Independent integer replay of the serialized quartic sweeps, N=145..494.

Run as python3 code/orbit/opening4_audit.py from the project root. This
checks the two endpoint records at each N, including dimensions, cut counts,
all stationary inequalities and promotions, without importing the generators
or running Lean. The geometric implications are proved in the Lean modules.
"""
from collections import Counter
from math import comb
from pathlib import Path
import re


RECORD = re.compile(
    r'private def cuts(\d+)_(\d+) : List ℕ :=\s*\[([0-9,\s]+)\]\s*'
    r'private theorem checked\1_\2 :\s*test ((?:[0-9]+ ){10})'
    r'cuts\1_\2 := by decide \+kernel\s*'
    r'theorem rank\1_\2 \(inp : Forest.Quartic.Inputs\) : Forest.Goal 4 \1 \2 :=\s*'
    r'prove inp checked\1_\2\b')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def weight(groups):
    return sum(width*count for width, count in groups)


def leaf(n, p, groups, promote=None):
    """Use the final copy of each width in decreasing order as the worst case."""
    M = comb(n, p)
    nonempty = []
    for width, count in groups:
        check(width > 0 and count >= 0, 'negative count or empty shape')
        if count:
            nonempty.append((width, count))
    check(weight(groups) <= M, 'leaf overflow')
    if not nonempty:
        return 0
    D = max(nonempty)[0]
    if promote is not None:
        check(p == 3 and n >= 12, 'outside ordinary cubic theorem')
        promoted = sum(k for d, k in nonempty if d > promote)
        check(promoted*(3*n-8) <= M, 'too many cubic tangents')
    prefix = 0
    for width, count in sorted(nonempty, reverse=True):
        prefix += width*count
        if promote is not None and width > promote:
            continue
        if prefix > width:
            check(prefix - width + (width-1)*D < M,
                  f'prefix too long for degree {p} in {n} at width {width}')
    return prefix


def horizontal(m, a, c, f, h):
    return [(4*m-15, a), (m-3, c), (1, f), (8*m-34, h)]


def vertical(n, A, B, h, l, y, z, bridge):
    """n=N-1, the first cubic summand. Cut this once into degrees 3 and 2."""
    check(n >= 16 and 0 <= z <= l and 0 <= 2*y <= A-l, 'invalid facet split')
    w = n-1
    left = [(3*w-8, B), (4, A-l-2*y), (1, z), (12, h), (7, y)]
    right = [(3, B+l), (1, y)]
    rank = leaf(w, 3, left, 12 if bridge else None) + leaf(w, 2, right)
    check(rank+l-z == (3*n-8)*B+4*A+12*h, 'vertical weight mismatch')
    return rank


def residual(m, i, w, e, u, t, h, bridge, stats):
    """m is the ambient dimension on entry to this cubic residual."""
    groups = [(3*m-8, i), (m-2, w), (4, e), (1, u), (8, h), (2*m-5, t)]
    b = m-3
    M = comb(m, 3)
    check(m >= 12 and min(i, w, e, u, t, h) >= 0, 'invalid residual')
    check(weight(groups) <= M, 'no room to restore cubic free lines')
    if (min(t, h, i, e) > 0 and u >= 9*b and u+4*e >= 21*b and
            (i+w+t)*(3*m-8) <= M):
        stats['cubic_direct'] += 1
        return leaf(m, 3, groups, 8)
    check(bridge and m >= 13 and min(t, h) > 0, 'extra cut unavailable')
    n = m-1
    room = comb(n, 2)-3*i-w-2*t
    l = (room-6)//3
    y = room-3*l
    check(0 <= l <= e-2*y and 6 <= y <= 8, 'invalid extra cut')
    left = [(3*n-8, i), (n-2, w), (4, e-l-2*y),
            (1, l), (8, h), (2*n-5, t), (7, y)]
    right = [(3, l+i), (1, w+y), (2, t)]
    rank = leaf(n, 3, left, 8)+leaf(n, 2, right)+u
    check(rank == weight(groups), 'extra cut loses columns')
    stats['cubic_extra'] += 1
    return rank


def verify(N, rank, data, cuts, bridge, stats):
    n, s, A, B, h, l, y, z, drop, first = data
    check((n+1, s) == (N, rank), 'endpoint label')
    check(h > 0 and A+B+2*h == s, 'invalid opening')
    v = vertical(n, A, B, h, l, y, z, bridge)
    m, a, c, f = n, A, B, 0
    initial = weight(horizontal(m, a, c, f, h))
    for step, integer in enumerate([first]+cuts):
        i = integer & 0xffff
        j = (integer >> 16) & 0xffff
        t = integer >> 32
        take = drop if step == 0 else 0
        check(m >= 13 and i <= a and 2*t <= j <= c-take, 'invalid quartic cut')
        parent = weight(horizontal(m, a, c, f, h))
        if step:
            check(parent <= comb(m, 4), 'no room to restore quartic free lines')
        cub = residual(m-1, i, j-2*t, a-i, c-j-take, t, h, bridge, stats)
        old_f = f
        m, a, c, f = m-1, a-i, c-j+i, t
        check(weight(horizontal(m, a, c, f, h))+cub+old_f+take == parent,
              'quartic cut loses columns')
        stats['quartic_cuts'] += 1
    check(m >= 12, 'invalid terminal dimension')
    leaf(m, 4, horizontal(m, a, c, f, h))
    expected = min(comb(N, 4), rank*(4*N-15))
    check(v+initial-drop == expected, 'endpoint rank mismatch')
    stats['endpoints'] += 1


def run(name, low, high):
    path = Path('lean/TR31') / name
    stats = Counter()
    seen = set()
    for file in sorted(path.glob('Rows*.lean')):
        source = file.read_text()
        records = list(RECORD.finditer(source))
        check(len(records) == source.count('private theorem checked') > 0,
              f'unrecognized row in {file}')
        for match in records:
            N, s = map(int, match.groups()[:2])
            cuts = [int(x) for x in match[3].split(',')]
            args = list(map(int, match[4].split()))
            check((N, s) not in seen, 'duplicate row')
            seen.add((N, s))
            try:
                verify(N, s, args, cuts, name == 'Bridge4', stats)
            except ValueError as err:
                raise ValueError(f'{file}, N={N}, s={s}: {err}') from err
    needed = set()
    for N in range(low, high+1):
        q, r = divmod(comb(N, 4), 4*N-15)
        needed.update(((N, q), (N, q+int(r > 0))))
    check(seen == needed, f'wrong endpoint set in {name}')
    print(f'{name} N={low}..{high} OK', dict(sorted(stats.items())))


if __name__ == '__main__':
    run('Bridge4', 145, 234)
    run('Opening4', 235, 494)

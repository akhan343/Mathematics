#!/usr/bin/env python3
"""Counts for the chain and finite-tree ranges used in the final assembly.

This script deliberately uses the independent replay of the uncompressed
tree records from audit_forest.py, restricted to dimensions before the
Bridge4 range. Execute from the project root, with assertions enabled.
"""
from collections import Counter
from math import comb
from pathlib import Path
import json
import re

import audit_forest as replay


def small_ranges():
    small = [(p, n) for p, top in enumerate((26, 20, 18, 17, 17), 4)
             for n in range(max(9, 2*p), top+1)]
    direct = [(p, n) for p, n in small if comb(n, p) < 6000]
    compact = sorted(set(small)-set(direct))
    assert compact == sorted([*replay.formats('compact'), *replay.formats('compact-extra')])
    print(len(small), 'small ordinary formats,', len(direct), 'direct and',
          len(compact), 'compact')
    print('compact', compact)


def middle4():
    stats = Counter()
    leaves = set()
    for p, n, s in replay.endpoints('middle4'):
        if n >= 145:
            continue
        path = Path(f'certificates/middle4/{p}_{n}_{s}.json')
        delta, x, y, *args = json.loads(path.read_text())
        left, right = replay.initial(p, n, s, delta, *args)
        replay.visit(left, x, p, n, leaves, stats)
        replay.visit(right, y, p, n, leaves, stats)
        stats['roots'] += 1
    leaves_used = stats['stationary']+stats['numeric']+stats['promote-3']+stats['promote-4']
    assert leaves_used == stats['split']+2*stats['roots']
    print('middle4 27..144', dict(sorted(stats.items())), len(leaves), 'distinct')
    print('ordinary starts', stats['promote-3']+stats['promote-4'])


def layers():
    text = Path('lean/TR31/Layered.lean').read_text()
    entries = re.findall(r'some (⟨.*⟩)\)', text)
    margins = []
    for entry in entries:
        a, b, h, f, g = json.loads(entry.replace('⟨', '[').replace('⟩', ']'))
        for step in (f, g):
            x, y, z, w, t, D, m, E, r = step
            margins.extend([(D, m), (E, r)])
    assert all(min(D, m) > 0 for D, m in margins)
    print(len(entries), 'layered plans,', len(margins), 'bounds,',
          'smallest D', min(D for D,m in margins),
          'smallest m', min(m for D,m in margins))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    small_ranges()
    middle4()
    layers()
    for family in ['compact', 'compact-extra', 'middle5']:
        replay.audit_routes(Path('.'), family)
    replay.audit_high(Path('.'), False, None)

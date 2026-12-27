"""Integer replay of the exclusion of flat unused edges at every minimum.

Run python3 -IB experiments/dualstress_flat.py.  Python 3.10 or newer.
Uses only the elementary chirotope enumeration in dualstress_neighbors.py.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dualstress_neighbors import (
    assignments, bits, labels, pairs, parity, signable, triples
)


def mask(t):
    return sum(1 << i for i in t)


def switches():
    fixed = sum(bits[t] for t in [(0, 1, 2), (0, 1, 3), (0, 1, 4),
                                    (0, 1, 5), (0, 2, 3), (1, 2, 3)])
    action = {}
    for r in range(64):
        value = sum(bits[t] for t in triples if parity(mask(t) & r))
        action[fixed & value] = value
    if len(action) != 64:
        raise ArithmeticError("incomplete sign action")
    return lambda s: s ^ action[s & fixed]


def menus(dependent):
    """For each unperturbed sign choice, every completion is necessary.

    The two output sets are the simultaneous nonsignable triples off and
    on the pair 01. We count all normalized assignments, even when their
    sets of completions agree.
    """
    normalize = switches()
    signs = set(assignments())
    allowed = {s: {t for t in triples if t not in dependent and not signable(t, s)}
               for s in signs}
    flips = [sum(bits[t] * b for t, b in zip(dependent, choice))
             for choice in product((0, 1), repeat=len(dependent))]
    for s in signs:
        extensions = [normalize(s ^ b) for b in flips]
        if all(s2 in signs for s2 in extensions):
            good = set.intersection(*(allowed[s2] for s2 in extensions))
            yield (tuple(sorted(mask(t) for t in good if t[:2] != (0, 1))),
                   frozenset(mask(t) for t in good if t[:2] == (0, 1)))


def possible_endpoints(data, minimum):
    """Union across every sign assignment admitting a given old subset."""
    out = {}
    for old, new in data:
        for n in range(minimum, len(old) + 1):
            for subset in combinations(old, n):
                out.setdefault(subset, set()).update(new)
    return out


cross = [mask((i, j)) for i in range(3) for j in range(3, 6)]
internal = [mask(p) for p in pairs if mask(p) not in cross]


def singleton_cells(subset, pair):
    cells = {}
    for t in subset:
        s = t & pair
        cells[s] = t if s not in cells else 0
    return [t for t in cells.values() if t]


def compatible(subset):
    """Mark cross-pair singletons and propagate nonzeros at exchanges."""
    required = {t: 0 for t in subset}
    for p in cross:
        for t in singleton_cells(subset, p):
            required[t] |= p
    for t in subset:
        exchanges = [t ^ u for u in subset if (t ^ u).bit_count() == 2]
        for p in exchanges:
            if p & required[t] or any(p != q and p & q for q in exchanges):
                required[t] |= p
    return all(required[t] & p != p for p in internal for t in singleton_cells(subset, p))


def single(t, expected):
    data = list(menus([t]))
    endpoints = possible_endpoints(data, 5)
    full = Counter()
    passed = Counter()
    for subset, new in endpoints.items():
        if not all(len({a & p for a in subset}) == 4 for p in cross):
            continue
        full[len(subset)] += 1
        if compatible(subset):
            passed[len(subset)] += 1
            if len(new) > 1:
                raise ArithmeticError((t, subset, new))
    print("Single dependency", t, "assignments", len(data))
    print("Cross coverage", sorted(full.items()), "survivors", sorted(passed.items()))
    if (len(data), dict(full), dict(passed)) != expected:
        raise ArithmeticError("coverage counts")


def double():
    data = list(menus([(0, 1, 2), (2, 3, 4)]))
    endpoints = possible_endpoints(data, 8)
    counts = Counter(map(len, endpoints))
    print("Double dependency, assignments", len(data), "old subsets", sorted(counts.items()))
    if len(data) != 48 or counts != {8: 54, 9: 6} or any(
            len(new) > 1 for new in endpoints.values()):
        raise ArithmeticError("double dependency")


if __name__ == "__main__":
    single((0, 1, 2), (120, {6: 50, 7: 360, 8: 792, 9: 678, 10: 216, 11: 24}, {10: 12}))
    single((3, 4, 5), (120, {6: 50, 7: 288, 8: 402, 9: 180, 10: 24}, {}))
    double()

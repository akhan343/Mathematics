"""Integer incidence check for the transversality of vanishing minors."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dualstress_flat import cross, internal, mask, singleton_cells, triples


def force_repeats(subset):
    # Each value is the union of the labels marked nonzero at that triple.
    marked = {t: 0 for t in subset}
    for t, u in combinations(subset, 2):
        if (t ^ u).bit_count() == 2:
            marked[t] |= t ^ u
            marked[u] |= t ^ u
    for p in cross:
        for t in singleton_cells(subset, p):
            marked[t] |= p
    need = {t: [] for t in subset}
    for p in internal:
        for t in singleton_cells(subset, p):
            if marked[t] & p == p:
                return None
            need[t].append(p)

    forced = 0
    for t, conditions in need.items():
        if not conditions:
            continue
        eligible = [1 << i for i in range(6) if not (marked[t] >> i & 1)]
        if any(all(p & z for p in conditions) for z in eligible):
            continue
        # Two zeros are necessary, one on each membership. A noncontact
        # reached by swapping them can have no other neighbour here.
        swaps = [i | j for i in eligible if t & i for j in eligible
                 if not t & j and all(p & (i | j) for p in conditions)]
        if all(any((t ^ swap ^ u).bit_count() == 2 for u in subset if u != t)
               for swap in swaps):
            forced += 1
    return forced


def main():
    available = [mask(t) for t in triples if t != (0, 1, 2)]
    coverage, survivors = Counter(), Counter()
    for n in range(5, 9):
        for subset in combinations(available, n):
            if any(len({t & p for t in subset}) < 4 for p in cross):
                continue
            coverage[n] += 1
            needed = force_repeats(subset)
            if needed is None:
                continue
            survivors[n, needed] += 1
            if (10 + n + 1) // 2 + needed <= 9:
                raise ArithmeticError((subset, needed))
    if coverage != {6: 297, 7: 2850, 8: 12222} or survivors != {
            (6, 6): 12, (7, 3): 12, (8, 1): 54, (8, 2): 36}:
        raise ArithmeticError("incidence enumeration")
    print("Covered subsets", sorted(coverage.items()))
    print("Support size and forced repetitions", sorted(survivors.items()))


if __name__ == "__main__":
    main()

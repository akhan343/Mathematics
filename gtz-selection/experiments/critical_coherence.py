#!/usr/bin/env python3
"""Exhaustive, integer-only check for the five-direction lemma in coherence.tex."""
from collections import Counter
from itertools import combinations, permutations, product


# Edges are read in lexicographic order.  The sign records a switching choice.
# Magnitudes 1,2 stand for small, large.
PATTERNS = {
    "nonpositive": None,
    "clique": (-2, -2, -2, -2, -2, -2),
    "single": (1, -2, -2, -2, -2, -2),
    "path": (1, -2, -2, 1, -2, 1),
    "cycle": (-2, 1, 1, -2, 1, 1, -2, -2, -2, -2),
    "two": (-2, 1, -2, -2, 1, -2, -2, -2, -2, -1),
    "large": (-2, -1, -2, -2, -1, -2, -2, -2, 2, -1),
}
E = list(combinations(range(5), 2))
T = [tuple(E.index(e) for e in combinations(t, 2)) for t in combinations(range(5), 3)]


def patterns():
    """Precompute each position of a template.
    Exactly the four incident slots of the omitted vertex are ignored.
    """
    by_slots = {}
    for name, values in PATTERNS.items():
        if values is None:
            continue
        n = 4 if len(values) == 6 else 5
        for p in permutations(range(5), n):
            for signs in product((-1, 1), repeat=n-1):
                s = (1,) + signs
                coeff = {
                    E.index(tuple(sorted((p[i], p[j])))): a*s[i]*s[j]
                    for a, (i, j) in zip(values, combinations(range(n), 2))
                }
                slots = tuple(sorted(coeff))
                by_slots.setdefault(slots, {})[tuple(coeff[k] for k in slots)] = name
    return by_slots


def graph_check():
    rules = patterns()
    counts = Counter()
    for magnitudes in product((1, 2), repeat=10):
        if any(all(magnitudes[k] == 1 for k in t) for t in T):
            continue
        # Switching makes all edges at vertex zero negative.
        for remaining in product((-1, 1), repeat=6):
            g = tuple(a*b for a, b in zip(magnitudes, (-1,)*4+remaining))
            if any(g[i]*g[j]*g[k] > 0 and magnitudes[i]+magnitudes[j]+magnitudes[k] != 5
                   for i, j, k in T):
                continue
            if max(g) < 0:
                counts["nonpositive"] += 1
                continue
            for slots, lookup in rules.items():
                key = tuple(g[k] for k in slots)
                if key in lookup:
                    counts[lookup[key]] += 1
                    break
            else:
                raise ArithmeticError(f"uncovered pattern {g}")
    if sum(counts.values()) != 1090:
        raise ArithmeticError("unexpected normalized population")
    return dict(sorted(counts.items()))


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]]) for j, x in enumerate(a[0]))


def corners():
    tests = []
    for edge in product(*[(0, 4) if v == 1 else (-7, -4) for v in PATTERNS["path"]]):
        a = [[12*int(i == j) for i in range(4)] for j in range(4)]
        for (i, j), v in zip(combinations(range(4), 2), edge):
            a[i][j] = a[j][i] = v
        tests.append(det(a))
    if len(tests) != 64 or min(tests) != 833:
        raise ArithmeticError("path determinant bound failed")
    return min(tests)


if __name__ == "__main__":
    print("Normalized graph population", graph_check())
    print("Minimum of 64 scaled path determinants", corners())

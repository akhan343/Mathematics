"""Exact parity and angle certificates for the contact bound on six rows.

All labels start at zero. Each orbit is represented by its missing
triples. For families excluded by parity the program reconstructs a
subset of sign equations whose sum is the impossible parity equation
0 = 1. For the remaining four orbits the program verifies the affine
angle constraints and the outcomes in the table in signcontact.tex.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations
from math import comb
from operator import xor


ROWS = tuple(range(6))
PAIRS = tuple(combinations(ROWS, 2))
TRIPLES = tuple(combinations(ROWS, 3))
ALL = frozenset(TRIPLES)


def require(test, text):
    if not test:
        raise ArithmeticError(text)


def equations(family, duplicates):
    """Use bit zero for the constant term, with all other bits variables."""
    variables = {}

    def var(tag):
        return 1 << variables.setdefault(tag, len(variables) + 1)

    label = {t: next((pair for pair in duplicates if set(pair) <= set(t)), t)
             for t in family}
    for t in sorted(family):
        for i in t:
            for j in ROWS:
                if j in t:
                    continue
                u = tuple(j if s == i else s for s in t)
                v = tuple(sorted(u))
                if v not in family or label[v] == label[t]:
                    continue
                parity = sum(a > b for a, b in combinations(u, 2)) % 2
                yield var(t) ^ var(v) ^ var((label[t], i)) ^ var((label[t], j)) ^ parity


def contradiction(family, duplicates=()):
    """Binary elimination with an explicit, separately verified XOR witness."""
    rows = list(equations(family, duplicates))
    pivots = {}
    for i, row in enumerate(rows):
        used = 1 << i
        while row > 1:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row, used
                break
            prev, mask = pivots[key]
            row ^= prev
            used ^= mask
        if row == 1:
            witness = [u for j, u in enumerate(rows) if (used >> j) & 1]
            require(reduce(xor, witness, 0) == 1, "invalid parity certificate")
            return len(witness)
    raise ArithmeticError("consistent signs for " + str(sorted(family)))


def orbit(holes):
    return {frozenset(tuple(sorted(p[i] for i in t)) for t in holes)
            for p in permutations(ROWS)}


def show(triples):
    return " ".join("".join(map(str, t)) for t in sorted(triples))


def distinct():
    seen = set()
    representatives = 0
    for missing in combinations(TRIPLES, 5):
        holes = frozenset(missing)
        if holes in seen:
            continue
        size = contradiction(ALL - holes)
        copies = orbit(holes)
        require(seen.isdisjoint(copies), "overlapping orbits")
        seen.update(copies)
        representatives += 1
        print(f"holes {show(holes)}  orbit={len(copies)}  equations={size}")
    require(len(seen) == comb(20, 5) and representatives == 43, "orbit count")
    print(f"Distinct kernels checked {len(seen)} families in {representatives} orbits.")


def repeated():
    # Singular pair 01 with extensions 2,3 gives exactly these forced holes.
    pattern = frozenset([(0, 1, 4), (0, 1, 5), (0, 2, 3), (1, 2, 3)])
    patterns = orbit(pattern)
    require(len(patterns) == 90, "ordered partition count")
    require(all(len(x & y) <= 2 for x, y in combinations(patterns, 2)),
            "two repeated pairs can coexist")
    # Retain 012 as the representative for the common kernel.
    base = ALL - pattern - {(0, 1, 3)}
    optional = sorted(base - {(0, 1, 2)})
    require(len(optional) == 14, "fifth hole count")
    for t in optional:
        size = contradiction(base - {t})
        print(f"repeated 01  additional hole {show([t])}  equations={size}")
    print(f"Repeated kernels checked {len(patterns)} patterns and {len(optional)} extra holes.")


def repeated_fourteen():
    # Pair 01 is repeated. Enumerate all choices of other repeated pairs.
    forced = {(0, 1, 4), (0, 1, 5), (0, 2, 3), (1, 2, 3)}
    optional = ALL - forced - {(0, 1, 2), (0, 1, 3)}
    tests = 0
    for extra in combinations(sorted(optional), 2):
        family = ALL - forced - set(extra)
        candidates = []
        for pair in PAIRS:
            extensions = [t for t in family if set(pair) <= set(t)]
            if len(extensions) != 2:
                continue
            complement = set().union(*extensions) - set(pair)
            if all(tuple(sorted(complement | {i})) not in family for i in pair):
                candidates.append(pair)
        require(candidates[0] == (0, 1), "missing repeated pair")
        for size in range(len(candidates)):
            for other in combinations(candidates[1:], size):
                pairs = [(0, 1)] + list(other)
                # Two different singular pairs in one contact would
                # give two independent kernel directions there.
                if any(sum(set(p) <= set(t) for p in pairs) > 1 for t in family):
                    continue
                contradiction(family, pairs)
                tests += 1
    require(tests == 98, "count of parity systems with a repeated pair")
    print(f"Fourteen with repeated kernels checked {tests} systems.")


def switch_basis(family):
    """Choose independent incidence vectors. Make these determinant signs +."""
    basis = {}
    free = []
    for t in sorted(family):
        row = sum(1 << i for i in t)
        while row:
            k = row.bit_length()
            if k not in basis:
                basis[k] = row
                break
            row ^= basis[k]
        if row == 0:
            free.append(t)
    return free


def angle_system(family, negative):
    """Propagate relative kernel signs using the parity equations."""
    system = []
    for t in sorted(family):
        links = []
        for i in t:
            for j in ROWS:
                if j in t:
                    continue
                u = tuple(j if x == i else x for x in t)
                v = tuple(sorted(u))
                if v in family:
                    parity = sum(x > y for x, y in combinations(u, 2))
                    parity += (v in negative) + (t in negative)
                    links.append((i, j, (-1)**parity))
        for root in (t[0], *(i for i in ROWS if i != t[0])):
            # First propagate from t[0]. Other roots check disconnected cycles.
            signs = {root: 1}
            for _ in ROWS:
                for i, j, a in links:
                    if i in signs and j in signs and signs[i] * signs[j] != a:
                        return None
                    if i in signs:
                        signs[j] = signs[i] * a
                    if j in signs:
                        signs[i] = signs[j] * a
            if root == t[0] and set(t) <= signs.keys():
                row = [signs[i] * signs[j] if i in t and j in t else 0
                       for i, j in PAIRS]
                system.append(row)
            if len(signs) == 6:
                break
    return system


def linear_solution(system):
    """Encode affine expressions in the 15 free coordinates plus a constant."""
    rows = [list(map(F, row + [1])) for row in system]
    pivots = {}
    for j in range(15):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[k] = rows[k], rows[pivot]
        rows[k] = [x / rows[k][j] for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][j]:
                rows[i] = [a - rows[i][j]*b for a, b in zip(rows[i], rows[k])]
        pivots[j] = k
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    result = []
    for j in range(15):
        if j not in pivots:
            result.append(tuple(F(int(i == j)) for i in range(16)))
        else:
            row = rows[pivots[j]]
            result.append(tuple(0 if i == j else -row[i] for i in range(15))
                          + (row[15],))
    return result


def matches(expressions, offsets, slopes, index=-1):
    """All switched coordinates must be offset/3 + slope * z[index]."""
    return all(a == slopes[i]*b + (F(offsets[i], 3) if j == 15 else 0)
               for i, row in enumerate(expressions)
               for j, (a, b) in enumerate(zip(row, expressions[index])))


def classify(system):
    values = linear_solution(system)
    if values is None:
        return "inconsistent"
    if any(not any(v[:-1]) and abs(v[-1]) > 1 for v in values):
        return "outside"
    # All coordinates used in the templates must come from strict pairs.
    require(all(any(row[i] for row in system) for i in range(15)), "unused pair")
    perm = (3, 2, 1, 0, 5, 4)
    for mask in range(32):
        bits = [(mask >> i) & 1 for i in ROWS]
        z = [tuple((-1)**(bits[i] + bits[j]) * x for x in v)
             for (i, j), v in zip(PAIRS, values)]
        if matches(z, [1,2,-2,-1,2, -2,2,-1,2, 1,-2,-1, -2,-1,0],
                   [0,-1,-1,0,1, -1,-1,0,1, 0,1,0, 1,0,1]):
            return "I"
        if matches(z, [-1,1,-1,0,-4, -1,1,4,4, -1,-4,0, 0,0,1],
                   [0,0,0,-1,-1, 0,0,1,1, 0,-1,-1, 1,1,0], -2):
            return "II"
        if all(bits[i] == bits[perm[i]] for i in ROWS) and all(
                v == values[PAIRS.index(tuple(sorted((perm[i], perm[j]))))]
                for (i, j), v in zip(PAIRS, z)):
            return "III"
    raise ArithmeticError(str(values))


def distinct_fourteen():
    seen = set()
    table = [
        ("015 024 035 125 134 234", 180, ["I", "outside"]),
        ("015 034 124 145 235 345", 180, ["II"]),
        ("014 015 024 135 234 235", 60, ["III"]),
        ("013 023 045 124 125 345", 30, ["inconsistent"]),
    ]
    for omitted, size_orbit, expected in table:
        holes = frozenset(tuple(map(int, t)) for t in omitted.split())
        family = ALL - holes
        require(len(family) == 14, "family size")
        copies = orbit(holes)
        require(len(copies) == size_orbit, "orbit size")
        require(seen.isdisjoint(copies), "overlapping orbits")
        seen.update(copies)
        free = switch_basis(family)
        outcomes = []
        for size in range(len(free)+1):
            for negative in combinations(free, size):
                system = angle_system(family, negative)
                if system is not None:
                    outcomes.append(classify(system))
        require(sorted(outcomes) == expected, "angle solutions")
        print(f"holes {show(holes)}  orbit={len(copies)}  {sorted(outcomes)}")
    count = 0
    for missing in combinations(TRIPLES, 6):
        holes = frozenset(missing)
        if holes in seen:
            continue
        size = contradiction(ALL - holes)
        copies = orbit(holes)
        require(seen.isdisjoint(copies), "overlapping orbits")
        seen.update(copies)
        count += 1
        print(f"holes {show(holes)}  orbit={len(copies)}  equations={size}")
    require(len(seen) == comb(20, 6) and count == 90, "orbit coverage")
    print(f"Fourteen with distinct kernels checked {count} parity and 4 angle orbits.")


if __name__ == "__main__":
    distinct()
    repeated()
    repeated_fourteen()
    distinct_fourteen()

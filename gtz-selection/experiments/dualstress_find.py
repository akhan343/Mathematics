"""Dependence supports of regular contact differentials in six rows.

All calculations use the Python standard library and exact integer arithmetic.
A surviving orbit has passed necessary tests only. See dualstress-circuits.tex.
"""
from itertools import combinations, permutations
from math import gcd

ROWS = tuple(range(6))
PAIRS = tuple(combinations(ROWS, 2))
TRIPLES = tuple(combinations(ROWS, 3))


def orbits():
    # Every orbit admits a labelling by nondecreasing degrees.
    for size in range(8, 13):
        seen = set()
        for family in combinations(TRIPLES, size):
            degree = tuple(sum(i in t for t in family) for i in ROWS)
            if degree != tuple(sorted(degree)):
                continue
            for i, j in PAIRS:
                count = sum(i in t and j in t for t in family)
                if 1 in (count, degree[i] - count, degree[j] - count,
                         size - degree[i] - degree[j] + count):
                    break
            else:
                if family not in seen:
                    for p in permutations(ROWS):
                        seen.add(tuple(sorted(tuple(sorted(p[i] for i in t))
                                              for t in family)))
                    yield family


def sign_system(family):
    # Linear forms over F_2. The low bit is the constant.
    variables = {}
    equations = []
    mixed = []

    def var(key):
        return 1 << variables.setdefault(key, len(variables) + 1)

    for a, t in enumerate(family):
        # Switch column probes and row directions independently.
        equations.append(var((a, 0)))
        if a == 0:
            equations.extend(var((0, i)) for i in ROWS[1:])
            equations.append(var(('f', 0)))
        for b, s in enumerate(family):
            if len(set(t) & set(s)) != 2:
                continue
            i, = set(t) - set(s)
            j, = set(s) - set(t)
            u = tuple(j if h == i else h for h in t)
            parity = sum(k > l for k, l in combinations(u, 2)) % 2
            equations.append(var(('p', a)) ^ var(('p', b))
                             ^ var((a, i)) ^ var((a, j)) ^ parity)
    for i in ROWS:
        for h in (False, True):
            mixed.append(tuple(var(('f', a)) for a, t in enumerate(family)
                               if (i in t) == h))
    for i, j in PAIRS:
        for h in (False, True):
            for k in (False, True):
                mixed.append(tuple(var(('f', a)) ^ var((a, i)) ^ var((a, j))
                                   for a, t in enumerate(family)
                                   if (i in t) == h and (j in t) == k))
    # In classes of size two the two summands have opposite signs.
    equations.extend(1 ^ m[0] ^ m[1] for m in mixed if len(m) == 2)
    pivots = {}
    for v in equations:
        while v > 1:
            k = v.bit_length() - 1
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
        if v == 1:
            return

    def reduced(v):
        for k in sorted(pivots, reverse=True):
            if v >> k & 1:
                v ^= pivots[k]
        return v

    clauses = [[reduced(m[0] ^ v) for v in m[1:]] for m in mixed if m]
    clauses = [tuple(sorted(set(m) - {0})) for m in clauses if 1 not in m]
    if () in clauses:
        return
    signs = {key: reduced(1 << k) for key, k in variables.items()}
    free = sorted(set(variables.values()) - set(pivots))
    for r in range(1 << len(free)):
        z = 1 + sum(((r >> i) & 1) << k for i, k in enumerate(free))
        if all(any((a & z).bit_count() % 2 for a in m) for m in clauses):
            yield {key: (-1) ** ((v & z).bit_count() % 2)
                   for key, v in signs.items()}


def pivots_of(rows):
    """Rows in echelon form with their rightmost pivots positive."""
    pivots = {}
    for row in rows:
        while any(row):
            j = max(i for i, x in enumerate(row) if x)
            if j not in pivots:
                pivots[j] = row if row[j] > 0 else [-x for x in row]
                break
            p = pivots[j]
            row = [x*p[j] - y*row[j] for x, y in zip(row, p)]
            g = gcd(*row)
            if g > 1:
                row = [x//g for x in row]
    return pivots


def can_have_signed_kernel(family, signs, primal):
    # A necessary condition is that the row space contain no nonzero
    # vector of a single weak sign after switching by the f signs.
    rows = [[signs['f', a] * signs[a, i] * signs[a, j]
             if (i in t) == primal and (j in t) == primal else 0
             for a, t in enumerate(family)] for i, j in PAIRS]
    n = len(family)
    pivots = pivots_of(rows)
    if len(pivots) == n:
        return False
    if len(pivots) == n - 1:
        free, = set(range(n)) - set(pivots)
        v = [int(i == free) for i in range(n)]
        for j, p in sorted(pivots.items()):
            value = -sum(x*y for x, y in zip(p, v))
            v = [x*p[j] for x in v]
            v[j] = value
        if min(v) <= 0:
            return False
    # The signed all-ones row must be in the row span by the affine
    # angular equations. For higher nullity no sign check is needed.
    rhs = [signs['f', a] for a in range(n)]
    return len(pivots_of(rows + [rhs])) == len(pivots)


def main():
    survivors = []
    total = 0
    for family in orbits():
        total += 1
        count = passed = 0
        for signs in sign_system(family):
            count += 1
            if all(can_have_signed_kernel(family, signs, h)
                   for h in (True, False)):
                passed += 1
        if passed:
            survivors.append(family)
        print(' '.join(''.join(map(str, t)) for t in family),
              'signs', count, 'surviving', passed)
    expected = [
        '012 013 024 034 125 135 245 345',
        '012 013 024 035 045 125 134 145 234 235',
        '012 013 014 015 023 045 123 145 234 235 245 345',
    ]
    if total != 13 or [' '.join(''.join(map(str, t)) for t in family)
                       for family in survivors] != expected:
        raise ArithmeticError('Unexpected surviving orbits')
    print('Exactly 3 of 13 orbits pass the necessary sign tests.')


if __name__ == '__main__':
    main()

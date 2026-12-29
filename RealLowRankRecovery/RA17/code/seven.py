"""Finite incidence check for the size-seven rank-three and rank-five pencils.

Usage: python3 -B code/seven.py
No floating-point arithmetic, optimization packages or imported data.
See research/seven.md for the reduction to these inequalities.
"""
from itertools import combinations
from functools import lru_cache


def labels(minimum, prefix=(), m=0):
    """All zero/parallel patterns in order of first occurrence. -1 means zero."""
    if len(prefix) == 7:
        if m >= minimum:
            yield prefix
        return
    for i in range(-1, m+1):
        yield from labels(minimum, prefix+(i,), max(m, i+1))


def families(lines):
    """Every subfamily with pairwise intersections of size at most one."""
    yield ()
    for i, line in enumerate(lines):
        rest = [other for other in lines[i+1:] if (line & other).bit_count() <= 1]
        for tail in families(rest):
            yield (line,)+tail


@lru_cache(None)
def rank_tables(m):
    # Each subset of m distinct nonzero projective points is a binary mask.
    candidates = [a for a in range(1 << m) if 3 <= a.bit_count() < m]
    tables = []
    for family in families(candidates):
        ranks = []
        for a in range(1 << m):
            if a.bit_count() <= 2:
                ranks.append(a.bit_count())
            elif any(a & line == a for line in family):
                ranks.append(2)
            else:
                ranks.append(3)
        saving = sum(sorted(line.bit_count()-2 for line in family)[-2:])
        tables.append((tuple(ranks), saving))
    return tables


def check_five():
    supports = [s for r in range(2, 6) for s in combinations(range(5), r)
                if s not in [(0, 4), (3, 4)]]
    rowsets = {s: [[j for j in range(7) if abs(i-j) in s] for i in range(7)]
               for s in supports}
    bounds = {s: 100 for s in supports}
    totals = [0]*8
    for p in labels(3):
        m, t = max(p)+1, 7-p.count(-1)
        totals[m] += 1
        for s in supports:
            sets = [sum(1 << a for a in set(p[j] for j in row) if a >= 0)
                    for row in rowsets[s]]
            for rank, saving in rank_tables(m):
                lower = sum(rank[a] for a in sets) - (t+2*m-9-saving)
                if lower < 2*len(s)-1:
                    raise ArithmeticError((s, p, rank, saving, lower))
                bounds[s] = min(bounds[s], lower)
    if totals[3:] != [1701, 1050, 266, 28, 1]:
        raise ArithmeticError(totals)
    counts = [len(rank_tables(m)) for m in range(3, 8)]
    if counts != [1, 5, 31, 352, 8389]:
        raise ArithmeticError(counts)
    print('Label patterns for 3 to 7 points:', totals[3:])
    print('Line families for 3 to 7 points:', counts)
    print('Support    lower bound    required')
    for s in supports:
        print(''.join(map(str, s)).ljust(11), str(bounds[s]).ljust(14), 2*len(s)-1)
    print('Passed all', len(supports), 'incidence inequalities.')
    return bounds


def check_three():
    dimensions = [4, 8, 6, 4, 4]
    bounds = {}
    print('Support    lower bound    required')
    for size in range(1, 6):
        for support in combinations(range(5), size):
            n = sum(dimensions[i] for i in support)
            required = n-1 if support != (0,) else n
            forbidden = [[j for j in range(7) if abs(i-j) not in support]
                         for i in range(7)]
            entries = 49 - sum(map(len, forbidden))
            # A rank-one matrix is supported on a full rectangle of allowed cells.
            dim = 0
            for length in range(1, 8):
                for cols in combinations(range(7), length):
                    rows = sum(set(cols).isdisjoint(row) for row in forbidden)
                    if rows:
                        dim = max(dim, rows+length-1)
            # A rank-two matrix determines its row space. Label its columns.
            for p in labels(2):
                m, t = max(p)+1, 7-p.count(-1)
                sets = [frozenset(p[j] for j in row if p[j] >= 0) for row in forbidden]
                # With no free row, two different one-dimensional row choices
                # are necessary in order to span a two-dimensional space.
                if all(sets) and len({a for a in sets if len(a) == 1}) < 2:
                    continue
                dim = max(dim, t+m-4+sum(max(0, 2-len(a)) for a in sets))
            if entries - dim < required:
                raise ArithmeticError((support, entries, dim, required))
            bounds[support] = entries - dim
            print(''.join(map(str, support)).ljust(11),
                  str(entries-dim).ljust(14), required)
    print('Passed all', len(bounds), 'incidence inequalities.')
    return bounds


if __name__ == '__main__':
    print('Minimum rank three')
    check_three()
    print('Minimum rank five')
    check_five()

"""Independent enumeration and vertex checks for plucker2faces.py.

Regenerates all discrete angle systems by direct binary elimination and
all closed cells by intersections of boundary planes. The reference
system generator and clipping routines are called only for comparison.
This does not audit the trigonometric test after cell enumeration.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import plucker2faces as primary

V = tuple(range(6))
T = tuple(combinations(V, 3))
E = tuple(combinations(V, 2))


def require(flag, note):
    if not flag:
        raise ArithmeticError(note)


def family_of(mask):
    return tuple(t for j, t in enumerate(T) if mask >> j & 1)


def partitions(family):
    """Cover all possibilities for repeated null lines."""
    opts = []
    for i, j in E:
        ext = tuple(t for t in family if i in t and j in t)
        if len(ext) != 2:
            continue
        four = set(ext[0] + ext[1])
        if sum(set(t) <= four for t in family) == 2:
            opts.append((ext, (i, j)))
    for k in range(len(opts) + 1):
        for chosen in combinations(opts, k):
            groups = {t: pair for ext, pair in chosen for t in ext}
            if len(groups) == 2*k:
                yield {t: groups.get(t, t) for t in family}


def sign_assignments(family, group):
    """Solve for determinant and probe signs simultaneously.

    Normalize the earliest independent incidence rows by switching.
    One probe bit per group is fixed, choosing the last row throughout.
    """
    basis, eq, keys = {}, [], {}

    def bit(key):
        return 1 << keys.setdefault(key, 1 + len(keys))

    for t in family:
        v = sum(1 << i for i in t)
        while v:
            k = v.bit_length()
            if k not in basis:
                eq.append(bit(t))
                basis[k] = v
                break
            v ^= basis[k]
        eq.append(bit((group[t], 5)))
        for i in V:
            bit((group[t], i))
        for s in family:
            if group[t] == group[s] or len(set(t) & set(s)) != 2:
                continue
            i, = set(t) - set(s)
            j, = set(s) - set(t)
            parity = sum(min(i, j) < h < max(i, j) for h in t) % 2
            eq.append(bit(t) ^ bit(s) ^ bit((group[t], i))
                      ^ bit((group[t], j)) ^ parity)
    piv = {}
    for v in eq:
        while v > 1:
            k = v.bit_length() - 1
            if k in piv:
                v ^= piv[k]
            else:
                piv[k] = v
                break
        if v == 1:
            return
    free = set(keys.values()) - set(piv)
    for bits in product([0, 1], repeat=len(free)):
        mask = 1 + sum(b << k for k, b in zip(free, bits))
        for k, v in sorted(piv.items()):
            mask |= ((v & mask).bit_count() % 2) << k
        yield {k: (-1)**(mask >> i & 1) for k, i in keys.items()}


def canonical(grid):
    """Orient the first nonzero terms on edges of a spanning forest."""
    roots = {i: {i} for i in V}
    sign = {i: 1 for i in V}
    for row in sorted(grid, key=lambda r: [i for i, v in enumerate(r) if v]):
        for k, (i, j) in enumerate(E):
            if not row[k] or roots[i] == roots[j]:
                continue
            h = sign[i]*sign[j]*row[k]
            left, right = roots[i], roots[j]
            for l in right:
                sign[l] *= h
            for l in left | right:
                roots[l] = left | right
    return tuple(sorted(tuple(row[k]*sign[i]*sign[j] for k, (i, j) in enumerate(E))
                        for row in grid))


def strictness(family, group):
    return tuple(len({group[t] for t in family if i in t and j in t}) > 1
                 for i, j in E)


def eliminate(grid):
    """Exact rational reduced rows, pivoting from the right."""
    piv = {}
    for row in grid:
        a = list(map(Fraction, row + (1,)))
        for j, p in sorted(piv.items(), reverse=True):
            if a[j]:
                a = [v - a[j]*w for v, w in zip(a, p)]
        if not any(a[:-1]):
            if a[-1]:
                return None
            continue
        j = max(i for i, t in enumerate(a[:-1]) if t)
        a = [t/a[j] for t in a]
        for k, p in piv.items():
            if p[j]:
                piv[k] = [v - p[j]*w for v, w in zip(p, a)]
        piv[j] = a
    return piv


def grids(family):
    out = set()
    for group in partitions(family):
        strict = strictness(family, group)
        for signs in sign_assignments(family, group):
            labels = list(family) + [p for p in set(group.values()) if len(p) == 2]
            raw = [tuple(signs[group.get(t, t), i]*signs[group.get(t, t), j]
                         if i in t and j in t else 0 for i, j in E)
                   for t in labels]
            grid = canonical(raw)
            if (grid, strict) in out:
                continue
            piv = eliminate(grid)
            if piv is None:
                continue
            if all(abs(row[-1]) < 1 or (abs(row[-1]) == 1 and not strict[i])
                   for i, row in piv.items() if sum(bool(v) for v in row[:-1]) == 1):
                out.add((grid, strict))
    return out


def homogeneous(v):
    denominator = lcm(*(x.denominator for x in v))
    return tuple(int(x*denominator) for x in v)


def det(m):
    if len(m) == 0:
        return 1
    if len(m) == 1:
        return m[0][0]
    if len(m) == 2:
        (a,b), (c,d) = m
        return a*d - b*c
    (a,b,c), (d,e,f), (g,h,i) = m
    return a*(e*i-h*f) - b*(d*i-f*g) + c*(d*h-e*g)


def kernel(rows, dim):
    h = tuple(((-1)**i)*det([u[:i]+u[i+1:] for u in rows])
              for i in range(dim+1))
    if not h[-1]:
        return None
    d = gcd(*h)*(1 if h[-1] > 0 else -1)
    return tuple(x//d for x in h)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def all_cells(family, strict, affine):
    """Intersect every subset of d boundary planes and assign branches."""
    dim = len(affine[0]) - 1
    base, strong, branches = [], [], []
    for i, v in enumerate(affine):
        for sign in (-1, 1):
            row = homogeneous([int(j == dim) + sign*t for j, t in enumerate(v)])
            base.append(row)
            if strict[i]:
                strong.append(row)
    for i, j, k in T:
        if (i, j, k) in family:
            continue
        ids = [E.index(x) for x in [(i,j), (i,k), (j,k)]]
        branches.append([
            homogeneous([a*x + b*y + a*b*z - int(u == dim)
                         for u, (x,y,z) in enumerate(zip(*(affine[l] for l in ids)))])
            for a, b in product([1,-1], repeat=2)])
    planes = set(base + sum(branches, []))
    seen, out = set(), defaultdict(set)
    for block in combinations(planes, dim):
        v = kernel(block, dim)
        if not v or v in seen:
            continue
        seen.add(v)
        if any(dot(h, v) < 0 for h in base):
            continue
        groups = [[h for h in g if dot(h, v) >= 0] for g in branches]
        for choice in product(*groups):
            out[choice].add(v)
    cells = []
    for choice, vertices in out.items():
        if any(all(dot(h, v) == 0 for v in vertices) for h in list(choice)+strong):
            continue
        cells.append(tuple(sorted(tuple(Fraction(t,v[-1]) for t in v[:-1])
                                  for v in vertices)))
    return sorted(cells)


def main():
    good = defaultdict(set)
    count = 0
    for mask, strict, grid, affine in primary.systems():
        family = family_of(mask)
        good[family].add((canonical(grid), strict))
        piv = eliminate(grid)
        require(piv is not None, "inconsistent system")
        require(len(piv) + len(affine[0]) == 16, "dimension")
        for j in range(len(affine[0]) - 1):
            require(tuple(int(j == i) for i in range(len(affine[0]))) in affine,
                    "missing unit coordinate")
        for row in grid:
            for j, coeff in enumerate(zip(*affine)):
                require(dot(row, coeff) == int(j == len(affine[0]) - 1), "affine map")
        if any(all(r[i] == 0 for r in grid) for i in range(15)):
            continue
        independent = all_cells(family, strict, affine)
        reference = sorted(primary.admissible(mask, strict, grid, affine))
        require(independent == reference, ("vertex mismatch", family))
        count += len(independent)
    seen, n, z = set(), 0, 0
    for absent in combinations(T, 7):
        family = tuple(t for t in T if t not in absent)
        if family in seen:
            continue
        n += 1
        for pi in permutations(V):
            seen.add(tuple(sorted(tuple(sorted(pi[i] for i in t)) for t in family)))
        result = grids(family)
        require(result == good.get(family, set()), ("grid mismatch", family))
        z += len(result)
    require((n, len(seen), z, count) == (161, 77520, 386, 197), "totals")
    print(f"{n} orbits, {len(seen)} families, {z} systems, {count} closed cells.")


if __name__ == "__main__":
    main()

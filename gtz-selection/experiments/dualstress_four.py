"""Four-dimensional angular cells with twelve contacts.

Run python3 -IB experiments/dualstress_four.py from the project directory.
The verifier uses rational arithmetic and integer Fourier expansions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import plucker2proof as proof
import plucker2twelve as charts


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def real_part(f, n):
    """Real parts are invariant under conjugation and sum(lambda)=1."""
    out = Counter()
    for b, a in f.items():
        if not a:
            continue
        sign = 1 if b >= (b[-1],)*len(b) else -1
        q, _ = divmod(sign*b[-1], n)
        out[tuple(sign*i-q*n for i in b)] += (-1)**(q % 2)*a
    out = {b: a for b, a in out.items() if a}
    h = gcd(n, *(gcd(*b) for b in out))
    if h == 1:
        return out, n
    return {tuple(i//h for i in b): a for b, a in out.items()}, n//h


def edge(f, n):
    """Choose an edge with small interpolation degree."""
    choices = []
    k = len(next(iter(f)))
    for i, j in combinations(range(k), 2):
        steps = {abs(b[i]-b[j]) for b in f}
        g = gcd(*steps) or n
        if g >= 2*n:
            g = gcd(g, n)
        choices.append((max(steps)//g, i, j, g))
    return min(choices)


@lru_cache(4096)
def terminal_table(d, g, n, k, q):
    """Chord powers at the last edge. Group the cosines by phase."""
    m = 2*n
    cols = [[0]*n for _ in range(2*d+1)]
    for t, powers in proof.powers(d, k):
        phase = (2*q+t*g) % (2*m)
        phase = min(phase, 2*m-phase)
        if phase == n:
            continue
        sign = 1
        if phase > n:
            phase = m-phase
            sign = -1
        for l, w in powers:
            cols[l][phase] += sign*w
    bounds = [proof.cosine(i, m) for i in range(n)]
    lo, hi = [], []
    for col in cols:
        a = b = 0
        for x, (r, s) in zip(col, bounds):
            a += x*(r if x >= 0 else s)
            b += x*(s if x >= 0 else r)
        lo.append(a)
        hi.append(b)
    return lo, hi, cols


def terminal(f, n, d, g):
    lower = [0]*(2*d+1)
    exact = []
    for (a, b), w in f.items():
        lo, hi, cols = terminal_table(d, g, n, (a-b)//g, b)
        lower = [v+w*u for v, u in zip(lower, lo if w > 0 else hi)]
        exact.append((cols, w))
    for l, v in enumerate(lower):
        if v >= 0:
            continue
        # Resolve a possible exact zero by reducing twice the real part.
        sums = Counter()
        for cols, w in exact:
            for r, x in enumerate(cols[l]):
                sums[r] += w*x
                sums[-r] += w*x
        require(not any(proof.reduced(sums, 2*n)), ("terminal sign", d, n, l))
    return len(lower)


def simplex(f, n):
    if not f:
        return 0
    d, i, j, g = edge(f, n)
    require(0 < g < 2*n, "chord angle")
    if len(next(iter(f))) == 2:
        return terminal(f, n, d, g)
    out = [Counter() for _ in range(2*d+1)]
    for b, w in f.items():
        base = tuple(2*r for r in b[:i]+b[i+1:j]+b[j+1:])
        for t, powers in proof.powers(d, (b[i]-b[j])//g):
            key = base+(2*b[j]+t*g,)
            for l, z in powers:
                out[l][key] += z*w
    return sum(simplex(*real_part(col, 2*n)) for col in out)


def certify(f, n, vs):
    """Change affine phases to homogeneous barycentric phases."""
    s = lcm(*(x.denominator for v in vs for x in v))
    vertices = [tuple(int(x*s) for x in v)+(s,) for v in vs]
    table = Counter()
    for w, a in f.items():
        table[tuple(sum(i*j for i, j in zip(w, v)) for v in vertices)] += a
    count = simplex(*real_part(table, n*s))
    terminal_table.cache_clear()
    return count


def relation(g):
    """Exact elimination of the twelve angular rows."""
    basis = {}
    rel = []
    for i, row in enumerate(g):
        v = tuple(row)+tuple(int(i == j) for j in range(len(g)))
        for k, b in basis.items():
            if v[k]:
                v = tuple(x*b[k]-y*v[k] for x, y in zip(v, b))
        if any(v[:15]):
            basis[next(j for j, x in enumerate(v) if x)] = v
        else:
            rel.append(v[15:])
    require(len(rel) == 1 and not sum(rel[0]), "angular relation")
    return rel[0]


def entry(row, i, j):
    return 1 if i == j else row[charts.pairs.index(tuple(sorted((i, j))))]


def triangles(family, grid):
    result = {}
    for row in grid:
        triple = tuple(sorted({i for z, e in zip(row, charts.pairs) if z for i in e}))
        require(len(triple) == 3 and sum(x*x for x in row) == 3, "triangle row")
        result[triple] = row
    require(len(result) == 12 and
            sum(1 << i for i, t in enumerate(combinations(range(6), 3))
                if t in result) == family, "angular family")
    return result


def complement(t):
    return tuple(i for i in range(6) if i not in t)


def dual_grid(rows, mean, permutation):
    """Determine each complementary null line's signs from adjacent triangles."""
    def angle(i, j):
        return (1+entry(mean, i, j))/2

    grid = []
    for t, r in rows.items():
        signs = {}
        for l in complement(t):
            # The absent face ensures the sign is constant throughout the cell.
            require(not all(tri in rows for tri in combinations(sorted(t+(l,)), 3)),
                    "complete four-set")
            i, j = next((i, j) for i, j in combinations(t, 2)
                        if tuple(sorted((i, j, l))) in rows)
            k = next(v for v in t if v not in (i, j))
            s = rows[tuple(sorted((i, j, l)))]
            difference = angle(i, k)-entry(r, j, k)*entry(s, j, l)*angle(i, l)
            planar = min(difference % 2, (-difference) % 2)
            require(planar != angle(k, l), "vanishing outside evaluation")
            signs[l] = entry(r, t[0], k)*(1 if planar > angle(k, l) else -1)
        grid.append(tuple(signs.get(permutation[i], 0)*signs.get(permutation[j], 0)
                          for i, j in charts.pairs))
    return charts.switched(grid)


@lru_cache(None)
def check_forms(A, vs, gap):
    """Return the number of terminal coefficients tested on the cell."""
    if not gap:
        require(len(vs) == 5, "pentad simplex")
        n, _, form = proof.components(A)
        return (certify(proof.add((-1, form(proof.PENTA[0]))), n, vs)
                + certify(form(proof.PENTA[3]), n, vs))
    mode, n, f = proof.fourier(A)
    require(mode == "polynomial", "gap expression")
    if len(vs) == 5:
        return certify(f, n, vs)
    require(len(vs) == 6 and
            all(2*v[2]+4*v[5] == 3*v[3]+3*v[4] for v in zip(*vs)),
            "two-simplex cover")
    return sum(certify(f, n, vs[:j]+vs[j+1:]) for j in (2, 5))


def audit_dim4(case):
    _, number, family, strict, grid, A, vs, poly = case
    require(len(A[0]) == 5 and len(grid) == 12, "four-dimensional system")
    mean = tuple(Q(sum(col), len(col)) for col in zip(*poly))
    require(all(abs(t) < 1 for t in mean), "a saturated pair")
    rows = triangles(family, grid)
    support = [t for t, a in zip(rows, relation(grid)) if a]
    for labels in (support, list(map(complement, support))):
        for i, j in charts.pairs:
            require(sum(i in t and j in t for t in labels) != 1, "regularity")
    if len(support) in (8, 12):
        return "relation of size "+str(len(support)), 0
    require(len(support) == 10 and all(strict) and family == 0xeccdc,
            "projective family")
    require(all(sum(i in t and j in t for t in support) == 2
                for i, j in charts.pairs), "two-fold cover")
    # These integer labels choose a proof method. Every sign is checked.
    dual = number in (5233, 5269, 5319, 5399)
    gap = number in (5319, 5357, 5485)
    if dual:
        permutation = (5, 4, 3, 2, 1, 0) if number == 5269 else (5, 3, 4, 1, 2, 0)
        grid = dual_grid(rows, mean, permutation)
        triangles(family, grid)
        a = charts.linear_solution([list(r) for r in grid])
        require(a is not None, "dual chart")
        cols = [j for j in range(15) if any(r[j] for r in a)]+[15]
        A = tuple(tuple(r[j] for j in cols) for r in a)
        cells = list(charts.admissible(family, strict, grid, A))
        require(len(cells) == 1, "dual domain")
        vs = cells[0]
    label = ("dual " if dual else "")+("gap" if gap else "pentads")
    return label, check_forms(A, vs, gap)


def run():
    cases, _ = charts.batch_cases()
    counts = Counter()
    tests = 0
    for case in cases:
        if len(case[5][0]) != 5:
            continue
        label, result = audit_dim4(case)
        print("System", case[1], label, result, flush=True)
        counts[label] += 1
        tests += result
    print("Representatives", sum(counts.values()), dict(counts))
    print("Terminal tests including shared certificates", tests)


if __name__ == "__main__":
    run()

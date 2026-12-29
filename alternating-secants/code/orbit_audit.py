#!/usr/bin/env python3
"""Independent verification of mixed exterior-power splitting trees.

From the repository root run:
    python3 code/orbit_audit.py --routes-only
    python3 code/orbit_audit.py --verify build/orbit-check

No discovery module is imported. See notes/orbit-audit.md for the implication
at each kind of node and the conditional status of incomplete audit modes.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, prod
from pathlib import Path
from subprocess import Popen, PIPE
import json
import sys

if not __debug__:
    raise RuntimeError("The checks use assertions. Run without -O.")


def exterior(vectors):
    """Integer coordinates by direct expansion in the exterior basis.

    Each vector lists (coordinate, coefficient) pairs. Repeated coordinates
    vanish and the sign is the parity of the number of inversions.
    """
    result = Counter()
    for terms in product(*vectors):
        indices = [i for i, _ in terms]
        if len(set(indices)) != len(indices):
            continue
        sign = (-1)**sum(i > j for i, j in combinations(indices, 2))
        result[sum(1 << i for i in indices)] += sign*prod(k for _, k in terms)
    return result


def independent_rows(columns):
    """First independent rows by increasing weight, using integer operations.

    Each subtraction multiplies the active row by a nonzero pivot first.
    Dividing by content only rescales. No finite field enters this step.
    """
    pivots = {}
    weights = []
    for mask in sorted(set().union(*(col.keys() for col in columns))):
        row = [col[mask] for col in columns]
        for k in sorted(pivots):
            v = pivots[k]
            if row[k]:
                row = [v[k]*x-row[k]*y for x, y in zip(row, v)]
        content = gcd(*row)
        if content:
            row = [x//content for x in row]
            k = next(i for i, x in enumerate(row) if x)
            pivots[k] = row
            weights.append(mask)
    return tuple(weights)


def torus_tables():
    """Exact pivot masks for the degree-four transfer in the first eight coordinates."""
    units = [((i, 1),) for i in range(8)]
    diag = [((i, 1), (i+4, 1)) for i in range(4)]
    frames = (units[:4], units[4:], diag)
    radial = [exterior(frame) for frame in frames]
    deleted = [frame[:i]+frame[i+1:] for frame in frames for i in range(4)]
    tangent = [exterior(frame+[e]) for frame in deleted for e in units]
    lower = [exterior(frame) for frame in deleted]
    upper = [exterior([e]+frame) for e in units for frame in frames]
    # Vary all four diagonal factors in the direction e_i - e_(i+4).
    deriv = Counter()
    for i in range(4):
        deriv.update(exterior(diag[:i]+[((i, 1), (i+4, -1))]+diag[i+1:]))
    assert all(deriv[m] == (2*(m & 15).bit_count()-4)*radial[2][m]
               for m in range(256))
    result = tuple(independent_rows(matrix)
                   for matrix in (tangent, lower, upper, radial, [*radial, deriv]))
    assert tuple(map(len, result)) == (50, 12, 12, 3, 4)
    # The transfer column lies in the first two tangent spaces but is a
    # new line relative to the three radial lines.
    assert len(independent_rows(tangent[:64])) == 34
    assert len(independent_rows([*tangent[:64], deriv])) == 34
    return result


TORUS = torus_tables()


def bitset(indices):
    return sum(1 << i for i in indices)


def check_shape(a, n, masks):
    last = -1
    for x in masks:
        assert last < x < 1 << n and x.bit_count() == a
        last = x


def complements(n, masks):
    largest = (1 << n)-1
    return tuple(largest-x for x in reversed(masks))


def tangent(n, mask):
    inside = [1 << i for i in range(n) if mask & (1 << i)]
    outside = [1 << i for i in range(n) if not mask & (1 << i)]
    return {mask, *(mask-i+j for i in inside for j in outside)}


def star(n, core):
    return tuple(core+(1 << i) for i in range(n) if not core & (1 << i))


@lru_cache(128)
def pair(a, n):
    # Two (a-1)-planes containing the same (a-2)-plane.
    assert 2 <= a < n
    core = bitset(range(a-2))
    masks = set(star(n, core+(1 << (a-2))))
    masks.update(star(n, core+(1 << (a-1))))
    assert len(masks) == 2*(n-a)+1
    return tuple(sorted(masks))


@lru_cache(8)
def double_transfer(p, n):
    """The two-plane transfer. Here n is the dimension AFTER splitting."""
    common = bitset(range(p-2))
    x, y = (p-2, p-1), (p, p+1)
    heads = [common+bitset(side) for side in (x, y)]
    left = sorted(tangent(n, heads[0]) | tangent(n, heads[1]))
    right = [base-(1 << i) for base in heads for i in range(p+2) if base & (1 << i)]
    right.extend(common-1+bitset((i, j)) for i in x for j in y)
    right.sort()
    check_shape(p, n, left)
    check_shape(p-1, n, right)
    assert len(left) == 2*(p*(n-p)+1)-4 and len(right) == 2*p+4
    return tuple(left), complements(n, right)


@lru_cache(8)
def triple_transfer(p, n):
    t, cof, extra, radial, extended = TORUS
    common = bitset(range(8, p+4))
    rest = [1 << i for i in range(p+4, n)]
    first = [common+i for i in t]
    second = [common+i for i in cof]
    first.extend(common+i+e for e in rest for i in cof)
    for j in range(8, p+4):
        partial = common-(1 << j)
        first.extend(partial+i for i in extra)
        first.extend(partial+i+e for e in rest for i in radial)
        second.extend(partial+i for i in (extended if j == 8 else radial))
    first.sort()
    second.sort()
    check_shape(p, n, first)
    check_shape(p-1, n, second)
    assert len(first) == 3*(p*(n-p)+1)-1 and len(second) == 3*p+1
    return tuple(first), complements(n, second)


@dataclass(frozen=True)
class State:
    a: int
    n: int
    # Number of tangents, stars, dual stars and independently chosen vectors.
    counts: tuple
    # Ordered pairs (coordinate masks of a single shape, multiplicity).
    other: tuple

    def sizes(self):
        a, b = self.a, self.n-self.a
        t, s, dual, _ = self.counts
        return [(a*b+1, t), (b+1, s), (a+1, dual),
                *((len(g), k) for g, k in self.other)]

    def weight(self):
        return self.counts[3]+sum(x*y for x, y in self.sizes())

    def capacity(self):
        return comb(self.n, self.a)

    def validate(self):
        assert 1 <= self.a < self.n and len(self.counts) == 4
        assert all(type(k) is int and k >= 0 for k in self.counts)
        assert all(g and type(k) is int and k > 0 for g, k in self.other)
        assert self.weight() <= self.capacity()

    def prefix(self):
        """Stationarity test at the last item of each constant-size run."""
        used, largest = 0, 0
        for extent, copies in sorted(self.sizes(), reverse=True):
            if not copies:
                continue
            before_last = used+(copies-1)*extent
            if before_last:
                D = max(largest, extent if copies > 1 else 0)
                assert before_last+(extent-1)*D < self.capacity(), (self, extent, D)
            used += extent*copies
            largest = max(largest, extent)
        assert used+self.counts[3] <= self.capacity()

    def numeric(self):
        """The order and the ordered transformations needed at this leaf."""
        a, n = self.a, self.n
        b = n-a
        t, s, dual, single = self.counts
        blocks = []
        if t:
            blocks.extend([tuple(sorted(tangent(n, bitset(range(a)))))]*t)
        if s:
            blocks.extend([star(n, bitset(range(a-1)))]*s)
        if dual:
            blocks.extend([complements(n, star(n, bitset(range(b-1))))]*dual)
        for shape, k in self.other:
            blocks.extend([shape]*k)
        if a > b:
            blocks = [complements(n, block) for block in blocks]
        for block in blocks:
            check_shape(min(a, b), n, block)
        order = sum(map(len, blocks))
        assert 0 < order == self.weight()-single
        assert n <= 26 and min(a, b) <= 10
        return min(a, b), n, tuple(sorted(blocks))


def recognize(a, n, counts, other):
    """Replace exact coordinate stars, dual stars and singletons by their types."""
    counts = list(counts)
    rest = Counter()
    for g, k in other:
        if not g or k == 0:
            continue
        if len(g) == 1:
            counts[3] += k
            continue
        if len(g) in (n-a+1, a+1):
            union = 0
            common = (1 << n)-1
            for mask in g:
                union |= mask
                common &= mask
            if len(g) == n-a+1 and common.bit_count() == a-1:
                counts[1] += k
                continue
            if len(g) == a+1 and union.bit_count() == a+1:
                counts[2] += k
                continue
        rest[g] += k
    state = State(a, n, tuple(counts), tuple(sorted(rest.items())))
    return state


def trim(state):
    """Drop the indicated excess as a sublist of individual basis vectors."""
    excess = state.weight()-state.capacity()
    if excess <= 0:
        return state
    t, s, dual, p = state.counts
    shapes = list(state.other)
    while excess > 0:
        if shapes:
            g, copies = shapes.pop()
            if copies > 1:
                shapes.append((g, copies-1))
        else:
            assert t > 0
            t -= 1
            g = tuple(sorted(tangent(state.n, bitset(range(state.a)))))
        drop = min(excess, len(g))
        excess -= drop
        if drop < len(g):
            shapes.append((g[drop:], 1))
    result = recognize(state.a, state.n, (t, s, dual, p), shapes)
    assert result.weight() == result.capacity()
    return result


def roots(p, N, s, delta):
    """Verify the two initial shapes and the effect of any truncation."""
    assert type(delta) is int
    n = N-1
    q = N-p
    size = p*q+1
    rho = comb(N, p)-size*s
    assert min(0, rho) <= delta <= max(0, rho)
    inside, transfer = divmod(s*(size-p)-comb(n, p)+delta, size-N)
    pairs, triples = divmod(transfer, 4)
    outside = s-inside-2*pairs-3*triples
    assert min(inside, outside, pairs, triples) >= 0
    two, three = [], []
    if pairs:
        two = [(block, pairs) for block in double_transfer(p, n)]
    if triples:
        three = [(block, triples) for block in triple_transfer(p, n)]
    other = [tuple(z[i] for z in (two, three) if z) for i in range(2)]
    left = State(p, n, (outside, inside, 0, 0), other[0])
    right = State(q, n, (inside, outside, 0, 0), other[1])
    assert left.capacity()-left.weight() == delta
    assert right.capacity()-right.weight() == rho-delta
    left, right = trim(left), trim(right)
    assert left.weight()+right.weight() == min(comb(N, p), size*s)
    return left, right


def split(state, axes, numbers):
    """Rebuild both children, checking the admissible range for every choice."""
    a, n = state.a, state.n
    b = n-a
    assert a >= 2 and b >= 2
    assert len(axes) == len(state.other)
    assert len(numbers) == 5 and all(type(k) is int and k >= 0 for k in numbers)
    i, j, l, x, y = numbers
    T, S, B, points = state.counts
    assert i <= T and j <= S and l <= B
    assert 2*x <= j and 2*y <= B-l
    assert (not x or a >= 3) and (not y or b >= 3)
    # For each inherited shape divide its coordinates according to the
    # designated axis. Removing the axis from all masks preserves order.
    parts = [[], []]
    for axis, (shape, multiplicity) in zip(axes, state.other):
        assert type(axis) is int and 0 <= axis < n
        lower = (1 << axis)-1
        bags = [[], []]
        for mask in shape:
            child = (mask & lower) + ((mask >> (axis+1)) << axis)
            bags[(mask >> axis) & 1].append(child)
        for side, bag in enumerate(bags):
            if bag:
                parts[side].append((tuple(bag), multiplicity))
    lc = (T-i, S-j+i, B-l-2*y, l+x)
    rc = (i, j-2*x, l+T-i, S-j+y)
    u = recognize(a, n-1, lc, parts[0])
    v = recognize(a-1, n-1, rc, parts[1])
    if y:
        item = complements(n-1, pair(b-1, n-1))
        u = State(u.a, u.n, u.counts, (*u.other, (item, y)))
    if x:
        item = pair(a-1, n-1)
        v = State(v.a, v.n, v.counts, (*v.other, (item, x)))
    assert u.weight()+v.weight()+points == state.weight()
    return u, v


def visit(state, tree, leaves, stats):
    state.validate()
    if tree == "bc":
        state.prefix()
        stats["prefix"] += 1
        return
    if tree in ("num", "fail", "direct"):
        leaves.add(state.numeric())
        stats["numeric"] += 1
        return
    assert type(tree) is list and len(tree) == 4
    axes, counts, left_tree, right_tree = tree
    left, right = split(state, axes, counts)
    stats["split"] += 1
    visit(left, left_tree, leaves, stats)
    visit(right, right_tree, leaves, stats)


def required():
    """The finite complement of the large-format theorem and ordinary supplement."""
    p = 6
    while True:
        n = 2*p
        while p*comb(n, p) < 41*n*(p*(n-p)+1)**3:
            already = (p == 6 and n <= 18) or (p in (7, 8) and n <= 17)
            if not already:
                m, d = comb(n, p), p*(n-p)+1
                for s in sorted({m//d, -(-m//d)}):
                    yield p, n, s
            n += 1
        if n == 2*p:
            # The separate monotonicity proof gives all higher degrees.
            assert p == 17
            return
        p += 1


def routes(folder, partial, max_n=None):
    expected = {f"{p}_{n}_{s}.json": (p, n, s) for p, n, s in required()}
    actual = {f.name for f in folder.glob("*_*_*.json")}
    assert actual <= expected.keys(), sorted(actual-expected.keys())[:3]
    if max_n is not None:
        actual = {name for name in actual if expected[name][1] <= max_n}
        assert all(name in actual for name, (_, n, _) in expected.items() if n <= max_n)
        partial = True
    if not partial:
        assert actual == expected.keys(), sorted(expected.keys()-actual)[:3]
    else:
        print("PARTIAL. Checking", len(actual), "of", len(expected), "required roots", file=sys.stderr)
    stats = Counter()
    leaves = set()
    for name in sorted(actual, key=expected.get):
        p, n, s = expected[name]
        try:
            delta, left_tree, right_tree = json.loads((folder/name).read_text())
            left, right = roots(p, n, s, delta)
            visit(left, left_tree, leaves, stats)
            visit(right, right_tree, leaves, stats)
        except Exception as error:
            raise ValueError(f"Failure in {name}") from error
    print("Torus ranks", tuple(map(len, TORUS)), file=sys.stderr)
    print(len(actual), "roots,", dict(stats), file=sys.stderr)
    print(len(leaves), "distinct numerical leaves", file=sys.stderr)
    return sorted(leaves)


def jobs(folder, keys):
    with (folder/"minors.txt").open() as source:
        for index, (a, n, blocks) in enumerate(keys):
            words = source.readline().split()
            m = sum(map(len, blocks))
            assert len(words) == m+2, (index, a, n, m, "missing or incomplete certificate")
            seed, det, *rows = map(int, words)
            assert 0 <= seed < 1 << 64 and 0 < det < 251
            assert len(set(rows)) == m and min(rows) >= 0 and max(rows) < comb(n, a)
            header = a, n, len(blocks), m, det
            fields = list(header)
            x = seed
            for block in blocks:
                fields.append(len(block))
                fields.extend(block)
                for _ in range(n*n):
                    x = (x*6364136223846793005+1442695040888963407) % (1 << 64)
                    fields.append((x >> 32) % 251)
            fields.extend(rows)
            fields.extend(range(m))
            yield " ".join(map(str, fields))+"\n", "OK "+" ".join(map(str, header))+"\n"
        assert not source.read().strip(), "unexpected extra certificates"


def verify(folder, keys, executable):
    proc = Popen([executable.resolve()], stdin=PIPE, stdout=PIPE, text=True)
    try:
        for i, (request, expected) in enumerate(jobs(folder, keys)):
            proc.stdin.write(request)
            proc.stdin.flush()
            response = proc.stdout.readline()
            assert response == expected, (i, expected, response)
            print(response, end="", flush=True)
        proc.stdin.close()
        assert not proc.stdout.read() and proc.wait() == 0
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait()
    print("Every required numerical leaf replayed", file=sys.stderr)


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--routes-only", action="store_true", help="skip all numerical leaf checks")
    modes.add_argument("--jobs", action="store_true", help="write the raw C++ inputs without replay")
    modes.add_argument("--verify", type=Path, help="path to an executable built from orbit_verify.cpp")
    parser.add_argument("--directory", type=Path, default=Path("certificates/orbits"))
    parser.add_argument("--partial", action="store_true", help="allow missing root files for a partial audit")
    parser.add_argument("--max-n", type=int, help="partial audit through this vector dimension")
    args = parser.parse_args()
    keys = routes(args.directory, args.partial, args.max_n)
    if args.routes_only:
        print("Routes only. Numerical leaves are hypotheses.", file=sys.stderr)
    elif args.jobs:
        for raw, _ in jobs(args.directory, keys):
            sys.stdout.write(raw)
    else:
        verify(args.directory, keys, args.verify)


if __name__ == "__main__":
    main()

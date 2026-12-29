"""Replay the compact, middle-four, middle-five and high-degree orbit certificates.

Run python3 code/audit_forest.py from the repository root. This uses only
the standard library. It reconstructs the uncompressed proof trees and
checks the binary witnesses by column elimination, without the search code,
the Lean checker, or Lean's left-inverse proposals. Use --pivots rows.jsonl
to save all selected ambient row masks in pivot order. All columns are used.

This checks the arithmetic, shape splitting, and exact finite rank inputs.
It does not prove the geometric lemmas or the lower-dimensional ordinary
cases needed in promotion. Those implications are separate Lean theorems.
"""
from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from math import comb
from pathlib import Path
from time import perf_counter
import json
import re

from binary_check import field, integers, unpack, rank_minor, require
from orbit_audit import (State, bitset, check_shape, complements, double_transfer,
                         split, star, tangent, trim)


FAMILIES = {
    'compact': ('Compact', 'Compact'),
    'compact-extra': ('CompactExtra', 'CompactExtra'),
    'middle4': ('MiddleFour', 'Fourth'),
    'middle5': ('MiddleFive', 'Middle'),
}


def formats(family):
    if family == 'middle4':
        yield from ((4, n) for n in range(27, 235))
    elif family == 'middle5':
        yield from ((5, n) for n in range(21, 82))
    elif family in ('compact', 'compact-extra'):
        for p, last in [(4, 26), (5, 20), (6, 18), (7, 17), (8, 17)]:
            for n in range(2*p, last+1):
                scale = comb(n, p)
                if (scale >= 10000 if family == 'compact' else 6000 <= scale < 10000):
                    yield p, n
    else:
        raise ValueError(family)


def endpoints(family):
    for p, n in formats(family):
        M, d = comb(n, p), p*(n-p)+1
        for s in sorted({M//d, -(-M//d)}):
            yield p, n, s


def initial(p, N, s, delta, *args):
    """Check the first tangent split, including repeated or trimmed runs."""
    assert type(delta) is int and len(args) <= 2 and all(type(t) is int for t in args)
    n, q = N-1, N-p
    M, d = comb(N, p), p*q+1
    assert p >= 3 and q >= 3 and s > 0
    rho = M-d*s
    assert min(0, rho) <= delta <= max(0, rho)
    target = s*(d-p)-comb(n, p)+delta
    B = args[0] if args else target//(d-N)
    C, rem = divmod(target-B*(d-N), 4)
    A = s-B-2*C
    assert rem == 0 and min(A, B, C) >= 0
    X, Y = double_transfer(p, n) if C else ((), ())
    left = State(p, n, (A, B, 0, 0), ((X, C),) if C else ())
    right = State(q, n, (B, A, 0, 0), ((Y, C),) if C else ())
    assert left.weight()+delta == left.capacity()
    assert right.weight()+rho-delta == right.capacity()
    left, right = trim(left), trim(right)
    if len(args) == 2:
        (g, k), *rest = left.other
        h = args[1]
        assert 0 < h < k
        left = State(p, n, left.counts, ((g, h), (g, k-h), *rest))
    assert left.weight()+right.weight() == min(M, s*d)
    for state, t, u, masks in [(left, A, B, X), (right, B, A, Y)]:
        assert state.counts[1:] == (u, 0, 0)
        assert state.counts[0] <= t
        extra = sum(k for g, k in state.other)
        ball = tangent(n, bitset(range(state.a)))
        pair_ok = extra <= C and all(set(g) <= set(masks) for g, _ in state.other)
        one_ok = extra+state.counts[0] <= t and all(set(g) <= ball for g, _ in state.other)
        assert pair_ok or one_ok
    return left, right


def dual(state):
    t, s, b, f = state.counts
    other = tuple((complements(state.n, g), k) for g, k in state.other)
    return State(state.n-state.a, state.n, (t, b, s, f), other)


def promoted(state, k, p, N):
    """Admissibility of induction and stationarity after its initial segment."""
    a, n = state.a, state.n
    assert type(k) is int and k >= 0
    assert 3 <= a <= p and max(2*a, 10) <= n < N
    sizes = [(d, j) for d, j in [*state.sizes(), (1, state.counts[3])] if j]
    charged = sum(j for d, j in sizes if d > k)
    assert charged*(a*(n-a)+1) <= state.capacity()
    for g, _ in state.other:
        if len(g) > k:
            ordinary = tangent(n, bitset(range(a)))
            reverse = tangent(n, bitset(range(n-a)))
            assert set(g) <= ordinary or set(complements(n, g)) <= reverse
    before, largest = 0, 0
    for d, j in sorted(sizes, reverse=True):
        last = before+(j-1)*d
        if d <= k and last:
            assert last+(d-1)*max(largest, d) < state.capacity()
        before += d*j
        largest = max(largest, d)
    assert before == state.weight()


def numeric_key(state):
    # Independent free lines need no columns. Use dual coordinates when shorter.
    a, n = state.a, state.n
    t, s, b, f = state.counts
    ordinary = tuple(sorted(tangent(n, bitset(range(a)))))
    spine = star(n, bitset(range(a-1)))
    face = complements(n, star(n, bitset(range(n-a-1))))
    runs = ((ordinary, t), (spine, s), (face, b), *state.other)
    blocks = [g for g, j in runs for _ in range(j)]
    if 2*a > n:
        blocks = [complements(n, g) for g in blocks]
        a = n-a
    assert 0 < sum(map(len, blocks)) == state.weight()-f
    for g in blocks:
        check_shape(a, n, g)
    return a, n, tuple(sorted(blocks))


def visit(state, tree, p, N, leaves, stats):
    state.validate()
    for g, _ in state.other:
        check_shape(state.a, state.n, g)
    if tree == 'bc':
        state.prefix()
        stats['stationary'] += 1
    elif tree == 'num':
        leaves.add(numeric_key(state))
        stats['numeric'] += 1
    elif type(tree) is list and len(tree) == 2 and tree[0] == 'dual':
        assert dual(dual(state)) == state
        visit(dual(state), tree[1], p, N, leaves, stats)
        stats['dual'] += 1
    elif type(tree) is list and len(tree) == 2 and tree[0] == 'pro':
        promoted(state, tree[1], p, N)
        stats[f'promote-{state.a}'] += 1
    else:
        assert type(tree) is list and len(tree) == 4
        axes, counts, x, y = tree
        assert type(axes) is list and type(counts) is list
        left, right = split(state, axes, counts)
        visit(left, x, p, N, leaves, stats)
        visit(right, y, p, N, leaves, stats)
        stats['split'] += 1


def audit_routes(root, family):
    folder = root/'certificates'/family
    files = {f'{p}_{N}_{s}.json': (p, N, s) for p, N, s in endpoints(family)}
    require({f.name for f in folder.glob('*.json')} == set(files),
            f'incomplete or unexpected endpoint set in {folder}')
    stats, leaves = Counter(), set()
    for name, (p, N, s) in files.items():
        try:
            data = json.loads((folder/name).read_text())
            assert type(data) is list and 3 <= len(data) <= 5
            delta, x, y, *args = data
            left, right = initial(p, N, s, delta, *args)
            visit(left, x, p, N, leaves, stats)
            visit(right, y, p, N, leaves, stats)
        except Exception as exc:
            raise ValueError(f'bad tree in {folder/name}') from exc
    print(family, len(files), 'roots', dict(stats), len(leaves), 'distinct minors', flush=True)
    return leaves


def read_witness(body):
    header = re.findall(r'public theorem valid : Independent (\d+) (\d+) groups :=', body)
    require(len(header) == 1, 'missing numerical leaf dimensions')
    p, n = map(int, header[0])
    words = integers(field(body, f'binaryGroups% {n} '))
    maps = integers(field(body, 'binaryMaps% '))
    key = p, n, tuple(unpack(x, n) for x in words)
    return key, maps


def witness_files(root, folder, prefix):
    path = root/'lean'/'TR31'/folder
    pattern = re.compile(r'^namespace ('+prefix+r'(?:Small)?[0-9]{4})\n(.*?)^end \1$',
                         re.MULTILINE | re.DOTALL)
    for source in sorted(path.glob('*.lean')):
        text = source.read_text()
        if 'binaryGroups% ' not in text:
            continue
        matches = pattern.findall(text)
        require(len(matches) == text.count('binaryGroups% '), f'bad witness in {source}')
        for label, body in matches:
            key, maps = read_witness(body)
            yield label, key, maps


def audit_witnesses(root, family, leaves, out):
    seen, labels = set(), set()
    total, largest = 0, 0
    for label, key, maps in witness_files(root, *FAMILIES[family]):
        require(label not in labels and key not in seen, f'duplicate witness {label}')
        require(key in leaves, f'unexpected numerical leaf {label}')
        p, n, blocks = key
        rows = rank_minor(p, n, blocks, maps)
        if out is not None:
            print(json.dumps([label, p, n, rows]), file=out)
        total += len(rows)
        largest = max(largest, len(rows))
        seen.add(key)
        labels.add(label)
    require(seen == leaves, f'missing {len(leaves-seen)} numerical witnesses')
    print(family, len(seen), 'minors, all determinant 1 mod 2,',
          total, 'columns, maximum order', largest, flush=True)


def layered_job(p, N, s, plan):
    """Verify both cuts by testing each occupied width directly."""
    A, B, h, left, right = plan
    q = N-p
    assert min(A, B, h) >= 0 and A+B+3*h == s

    def cap(R, widths, D, m):
        active = [(d, count) for d, count in widths if d and count]
        assert D >= max((d for d, count in active), default=0)
        # Free lines fill the residual capacity, possibly with a surplus.
        for d, _ in active:
            if d > 1:
                total = sum(e*j for e, j in active if e >= d)
                assert total+(d-1)*(D-1) <= R
        # Check both supplied layer bounds as well as the direct inequalities.
        heavy = sum(d*j for d, j in active if d > m)
        occupied = sum(d*j for d, j in active if d > 1)
        assert heavy+max(D-1, 0)**2 <= R
        assert occupied+max(m-1, 0)*max(D-1, 0) <= R
        return min(R, sum(d*j for d, j in active))

    def side(a, b, tangents, stars, u, v, params):
        x, y, z, w, t, D, m, E, r = params
        assert min(params) >= 0 and x+y == tangents and z+w+2*t == stars
        raw = tangents*(a*b+1)+stars*(b+1)+h*(u+v)
        L = [(a*(b-1)+1, x), (b, y+z), (1, t), (u, h)]
        R = [(a, x), ((a-1)*b+1, y), (1, z), (b+1, w), (2*b+1, t), (v, h)]
        assert raw == sum(d*j for d, j in L+R)
        rank = cap(comb(a+b-1, a), L, D, m)+cap(comb(a+b-1, a-1), R, E, r)
        assert rank == min(comb(a+b, a), raw)
        return rank

    first = side(p, q-1, A, B, 3*(p*(q-2)+1)-1, 3*p, left)
    second = side(q, p-1, B, A, 0, 3*p+1, right)
    assert first+second == min(comb(N, p), s*(p*q+1))


def remaining_high(root):
    """Enumerate the full finite range up to the ratio cutoff independently."""
    path = root/'lean/TR31/Layered.lean'
    pattern = re.compile(r'^  \(\((\d+),(\d+),(\d+)\), (none|some ⟨.*⟩)\)(?:,|\])$', re.M)
    text = path.read_text()
    jobs = {}
    for p, n, s, desc in pattern.findall(text):
        key = int(p), int(n), int(s)
        assert key not in jobs
        jobs[key] = None if desc == 'none' else literal_eval(
            desc[5:].replace('⟨', '(').replace('⟩', ')'))
    expected = set()
    for p in range(6, 18):
        n = 2*p
        while p*comb(n, p) < 41*n*(p*(n-p)+1)**3:
            m, d = comb(n, p), p*(n-p)+1
            for s in {m//d, -(-m//d)}:
                expected.add((p, n, s))
            n += 1
        assert (n == 2*p) == (p == 17)
    require(set(jobs) == expected, 'incorrect list of layered jobs')
    remaining = []
    for task, plan in jobs.items():
        if plan is None:
            remaining.append(task)
        else:
            layered_job(*task, plan)
    recorded, = re.findall(r'def remaining : List Job := (\[[^\]]*\])', text)
    recorded = literal_eval(recorded)
    require(remaining == recorded, 'incorrect residue after the two-cut bound')
    small = {key for key in remaining if key[1] <= (18 if key[0] == 6 else 17)}
    print('high', len(jobs), 'endpoints,', len(jobs)-len(remaining),
          'layered,', len(small), 'delegated to the small-format proofs', flush=True)
    return set(remaining)-small


class HighReader:
    """Read only the numeral, coordinate and tree data from a generated High case."""
    def __init__(self, text, stats, labels):
        self.rest = text
        self.stats = stats
        self.labels = labels

    def take(self, pattern):
        match = re.match(r'\s*'+pattern, self.rest)
        require(match is not None, 'bad tree token near '+self.rest[:60])
        self.rest = self.rest[match.end():]
        return match.groups()

    def record(self):
        values, = self.take(r'⟨([\d,\[\]\(\)]+)⟩')
        return literal_eval('['+values+']')

    def state(self):
        a, n, t, s, b, f, extra = self.record()
        return State(a, n, (t, s, b, f), tuple((tuple(g), k) for g, k in extra))

    def tree(self, state):
        state.validate()
        for g, _ in state.other:
            check_shape(state.a, state.n, g)
        tag, = self.take(r'(\.bc|\(\.num|\(\.cut)')
        if tag == '.bc':
            state.prefix()
            self.stats['stationary'] += 1
            return
        if tag == '(.num':
            a, n, label, proof = self.take(
                r'(\d+) (\d+) TR31\.Binary\.(\w+)\.groups TR31\.Binary\.(\w+)\.valid')
            key = numeric_key(state)
            assert label == proof and key[:2] == (int(a), int(n))
            assert self.labels.setdefault(label, key) == key
            self.stats['numeric'] += 1
        else:
            *numbers, axes = self.record()
            x, y = split(state, axes, numbers)
            self.tree(x)
            self.tree(y)
            self.stats['split'] += 1
        self.take(r'\)')

    def check(self, p, N, s):
        p0, n0, s0, A, B, C = map(int, self.take(r'(\d+) (\d+) (\d+) (\d+) (\d+) (\d+)'))
        assert (p0, n0, s0) == (p, N, s) and A+B+2*C == s
        d = p*(N-p)+1
        delta = B*(d-N)+4*C-s*(d-p)+comb(N-1, p)
        left, right = initial(p, N, s, delta, B)
        assert left == self.state() and right == self.state()
        self.tree(left)
        self.tree(right)
        assert not self.rest.strip()


def audit_high(root, binary, out):
    remaining = remaining_high(root)
    pattern = re.compile(r'private theorem test_r_(\d+)_(\d+)_(\d+) : '
                         r'(?:root|fastRoot) basic (.*?) := by decide \+kernel', re.S)
    stats, labels = Counter(), {}
    for src in sorted((root/'lean/TR31/High').glob('Case*.lean')):
        text = src.read_text()
        cases = pattern.findall(text)
        assert cases and len(cases) == text.count('private theorem test_r_')
        for a, n, s, body in cases:
            job = int(a), int(n), int(s)
            try:
                remaining.remove(job)
                HighReader(body, stats, labels).check(*job)
            except Exception as exc:
                raise ValueError(f'bad high tree {job} in {src}') from exc
            stats['roots'] += 1
    require(not remaining, 'incomplete high trees')
    print('high', dict(stats), len(labels), 'distinct minors', flush=True)
    if not binary:
        return
    used = set()
    total, largest, patches = 0, 0, 0
    for folder, prefix in [('High', 'Patch'), ('Binary', 'Leaf')]:
        for label, key, maps in witness_files(root, folder, prefix):
            if prefix == 'Leaf' and label not in labels:
                continue
            require(label not in used and labels.get(label) == key, 'incorrect high leaf '+label)
            p, n, blocks = key
            rows = rank_minor(p, n, blocks, maps)
            if out is not None:
                print(json.dumps([label, p, n, rows]), file=out)
            used.add(label)
            total += len(rows)
            largest = max(largest, len(rows))
            patches += prefix == 'Patch'
    require(used == set(labels), 'missing high leaf witnesses')
    print('high', len(used), 'minors including', patches, 'patches, all determinant 1 mod 2,',
          total, 'columns, maximum order', largest, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path('.'))
    families = [*FAMILIES, 'high']
    parser.add_argument('--family', choices=families)
    parser.add_argument('--routes-only', action='store_true')
    parser.add_argument('--pivots', type=Path)
    args = parser.parse_args()
    if args.routes_only and args.pivots:
        parser.error('pivot output requires binary verification')
    out = args.pivots.open('w') if args.pivots else None
    try:
        if args.routes_only:
            print('Partial replay. No binary determinants are checked.')
        for family in [args.family] if args.family else families:
            start = perf_counter()
            if family == 'high':
                audit_high(args.root, not args.routes_only, out)
            else:
                leaves = audit_routes(args.root, family)
                if not args.routes_only:
                    audit_witnesses(args.root, family, leaves, out)
            print(f'{family} completed in {perf_counter()-start:.2f} seconds', flush=True)
    finally:
        if out is not None:
            out.close()


if __name__ == '__main__':
    main()

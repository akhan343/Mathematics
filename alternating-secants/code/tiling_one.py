"""Optional binary splitting of the cubic one-cut tests.

The search only selects combinatorial counts and integer minor indices.
Independent replay compares each file against the prescribed support
and column restrictions and runs the ordinary exact cofactor checker.
See tiling.tex and notes/tiling.md.
"""
import argparse
from itertools import product
from math import comb
from pathlib import Path
from subprocess import run, PIPE
from typing import NamedTuple

from tiling_cells import Cell


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


class Problem(NamedTuple):
    m: int
    width: int
    full: int
    partial: int
    tags: int

    def rows(self):
        return comb(self.m + self.width, 3) - comb(self.m, 3)

    def columns(self):
        n = self.m + self.width
        return self.full * (3*n - 8) + self.partial * (n - 2) + 3*self.width*self.tags

    def target(self):
        return min(self.rows(), self.columns())


class Split(NamedTuple):
    left: Problem
    right: Problem
    mixed: int
    inherited_left: int
    inherited_right: int
    inherited_mixed: int

    def crossing_rows(self):
        a, b, m = self.left.width, self.right.width, self.left.m
        return a*b*(2*m + a + b - 2)//2

    def crossing_columns(self):
        left, right = self.left, self.right
        a, b = left.width, right.width
        n = left.m + a + b
        p, q = self.inherited_left, self.inherited_right
        return (3*b*left.full + 3*a*right.full
                + (left.partial - p)*(2*n - 6 + b)
                + (right.partial - q)*(2*n - 6 + a)
                + self.mixed*(3*n - 8)
                + p*b + q*a + self.inherited_mixed*(n - 2))

    def validate(self, problem):
        """Account for frames and target order independently of the search."""
        x, y = self.left, self.right
        p, q, r = self.inherited_left, self.inherited_right, self.inherited_mixed
        require(x.m == y.m == problem.m and x.tags == y.tags == problem.tags, 'tags')
        require(x.width + y.width == problem.width, 'partition')
        require(min(x.full, y.full, x.partial - p, y.partial - q,
                    self.mixed, p, q, r) >= 0, 'negative allocation')
        require(x.full + y.full + x.partial - p + y.partial - q + self.mixed
                == problem.full, 'full frame count')
        require(p + q + r == problem.partial, 'partial frame count')
        rows, cols = self.crossing_rows(), self.crossing_columns()
        require(rows + x.rows() + y.rows() == problem.rows(), 'row sum')
        require(cols + x.columns() + y.columns() == problem.columns(), 'column sum')
        require(min(rows, cols) + x.target() + y.target() == problem.target(), 'order sum')


def options(problem, width, gap):
    """Diagonal counts having signed row surplus between 0 and gap."""
    m, _, full, partial, tags = problem
    n = m + width
    leftover = comb(n, 3) - comb(m, 3) - 3*width*tags
    for f in range(full + 1):
        rest = leftover - f*(3*n - 8)
        if rest < min(gap, 0):
            break
        lo = max((rest - max(0, gap) + n - 3)//(n - 2), 0)
        hi = min(partial + full - f, (rest - min(0, gap))//(n - 2))
        for g in range(lo, hi + 1):
            yield Problem(m, width, f, g, tags), rest - g*(n - 2)


def splits(problem):
    m, width, full, partial, _ = problem
    gap = problem.rows() - problem.columns()
    # Narrow slices in the smallest formats can have their own rank losses.
    min_width = 8 if m < 10 else 4
    for a in range(width//2, min_width - 1, -1):
        right = list(options(problem, width - a, gap))
        for x, dx in options(problem, a, gap):
            for y, dy in right:
                if (gap - dx - dy)*gap < 0:
                    continue
                p = min(partial, x.partial)
                q = min(partial - p, y.partial)
                mixed = full - x.full - y.full - x.partial - y.partial + p + q
                if mixed >= 0:
                    yield Split(x, y, mixed, p, q, partial - p - q)


def plan(problem):
    """Minimize largest row count, allowing one further split on the right."""
    candidates = []
    for root in splits(problem):
        a = max(root.left.rows(), root.crossing_rows())
        b = root.right.rows()
        child = None
        if problem.m >= 10 and b > a:
            for alt in splits(root.right):
                score = max(alt.right.rows(), alt.crossing_rows())
                if score < b:
                    b, child = score, alt
                if score <= a:
                    break
        key = max(a, b), child is not None, root.left.partial + root.right.partial
        candidates.append((key, root, child))
    _, root, child = min(candidates, key=lambda c: c[0])
    root.validate(problem)
    if child is not None:
        child.validate(root.right)
    return root, child


class Test(Cell):
    def __init__(self, m, a, b=0):
        super().__init__([a, b, 0], m, seed=1)
        self.blocks = [range(a), range(a, a + b)]

    def restricted(self, side=None, tag=0):
        """A full frame whose first two vectors avoid the opposite block,
        or a partial frame using only its third replacement slot.
        """
        z = len(self.frames)
        ids = self.blocks[tag - 1] if tag else ()
        if side is not None:
            x, y = self.blocks[side], self.blocks[1 - side]
            piv = [x[0], x[1], y[0]]
        else:
            piv = [i for i in range(self.n) if i not in ids][:3]
        entries = []
        for i, j in product(range(self.n), range(3)):
            if i in piv:
                v = int(i == piv[j])
            elif i in ids or (side is not None and j < 2 and i in y):
                v = 0
            else:
                v = next(self.rand)
            entries.append(v)
            if side is not None:
                take = (j < 2 and i not in piv) or (j == 2 and i in y)
            elif tag:
                take = j == 2 and i in ids
            else:
                take = j == 2 and i not in piv[:2]
            if take:
                self.cols.append((3*z + j)*self.n + i)
        self.frames.append([tag, *entries])

    def extract(self, exe, path):
        """Use selection only to choose a square minor and claim its residue."""
        a, b, _ = self.sizes
        data = [self.n, a, b, len(self.frames), len(self.cols)]
        for frame in self.frames:
            data.extend(frame[1:])
        data.extend(self.cols)
        selection = run([exe], input=' '.join(map(str, data)), text=True,
                        stdout=PIPE, check=True).stdout.splitlines()
        with path.open('w') as out:
            print(3, self.n, len(self.frames), *self.sizes, selection[0], file=out)
            for frame in self.frames:
                print(*frame, file=out)
            print(*selection[1:], sep='\n', file=out)

    def validate(self, path, order, exe):
        """Recompute the prescribed frames and legal columns before replay.
        The replay program checks rows, distinctness and determinant.
        """
        with path.open() as f:
            header = list(map(int, next(f).split()))
            require(header[:-1] == [3, self.n, len(self.frames), *self.sizes, order],
                    f'wrong order or dimensions in {path}')
            for frame in self.frames:
                require(frame == list(map(int, next(f).split())), f'wrong frame in {path}')
            indices = list(map(int, f.read().split()))
            require(len(indices) == 2*order and set(indices[order:]) <= set(self.cols),
                    f'invalid crossing or partial column in {path}')
        run([exe, str(path)], check=True)


def diagonal(problem):
    x = Test(problem.m, problem.width)
    for _ in range(problem.full):
        x.add(0)
    for _ in range(problem.partial):
        x.restricted()
    for _ in range(problem.tags):
        x.add(1)
    require(len(x.cols) == problem.columns(), 'diagonal count')
    return x


def crossing(split):
    left, right = split.left, split.right
    p, q = split.inherited_left, split.inherited_right
    x = Test(left.m, left.width, right.width)
    for _ in range(left.full):
        x.add(2)
    for _ in range(right.full):
        x.add(1)
    for _ in range(left.partial - p):
        x.restricted(0)
    for _ in range(right.partial - q):
        x.restricted(1)
    for _ in range(split.mixed):
        x.add(0)
    for _ in range(p):
        x.restricted(tag=2)
    for _ in range(q):
        x.restricted(tag=1)
    for _ in range(split.inherited_mixed):
        x.restricted()
    require(len(x.cols) == split.crossing_columns(), 'crossing count')
    return x


def cells(split, child=None):
    yield diagonal(split.left), split.left.target()
    if child:
        yield from cells(child)
    else:
        yield diagonal(split.right), split.right.target()
    yield crossing(split), min(split.crossing_rows(), split.crossing_columns())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dir', type=Path, nargs='?', default=Path('build/tiling-one'))
    parser.add_argument('--extract', help='compiled code/tiling_extract.cpp, emits witnesses')
    parser.add_argument('--verify', help='compiled code/verify.cpp, validates witnesses')
    args = parser.parse_args()
    if args.extract:
        args.dir.mkdir(parents=True, exist_ok=True)
    largest = count = 0
    for m, e in product(range(3, 30), (0, 1)):
        tags = (9*m*m - 3*m + 10)//162 + e
        problem = Problem(m, 27, 3*m + 40, 0, tags)
        require(problem.target() == (problem.rows() if e else problem.columns()),
                'wrong side of expected dimension')
        root, child = plan(problem)
        print(f'm={m} e={e} target={problem.target()}', root, child, flush=True)
        total = 0
        for j, (test, order) in enumerate(cells(root, child)):
            path = args.dir / f'one-{m}-{e}-{j}.txt'
            if args.extract:
                test.extract(args.extract, path)
            if args.verify:
                test.validate(path, order, args.verify)
            total += order
            largest = max(largest, order)
            count += 1
        require(total == problem.target(), 'total test order')
    print(f'54 one-cut targets, {count} cells, largest order {largest}')


if __name__ == '__main__':
    main()

"""Optional cubic two- and three-cut cells for the integral tiling argument.

Run python3 code/tiling_cells.py build/tiling-cells then
build/replay build/tiling-cells/*.txt. The latter is built from code/verify.cpp.
"""
from itertools import product
from pathlib import Path
import sys


def stream(seed):
    while True:
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield (seed >> 32) % 251


class Cell:
    def __init__(self, sizes, rest, seed):
        self.sizes = sizes
        self.n = sum(sizes) + rest
        self.rand = stream(seed)
        self.frames = []
        self.cols = []

    def add(self, tag, mask=None, slots=(0, 1, 2)):
        """Select untagged chart columns, or tagged columns in the listed slots.

        mask gives the nine-coordinate slice containing each frame vector.
        """
        z = len(self.frames)
        n = self.n
        ids = range(sum(self.sizes[:tag-1]), sum(self.sizes[:tag])) if tag else ()
        chart = [i for i in range(n) if i not in ids][:3]
        entries = []
        for i, j in product(range(n), range(3)):
            if mask is not None:
                entries.append(next(self.rand) if i // 9 == mask[j] else 0)
            elif i in ids:
                entries.append(0)
            elif i in chart:
                entries.append(int(i == chart[j]))
            else:
                entries.append(next(self.rand))
        self.frames.append([tag, *entries])
        for i, j in product(range(n), slots):
            if i in ids or (not tag and (i not in chart or i == j == 0)):
                self.cols.append((3 * z + j) * n + i)

    def write(self, path, order, det):
        if len(self.cols) != order:
            raise ValueError('column count disagrees with target order')
        with path.open('w') as out:
            print(3, self.n, len(self.frames), *self.sizes, order, det, file=out)
            for frame in self.frames:
                print(*frame, file=out)
            print(*range(order), file=out)
            print(*self.cols, file=out)


def generate(dst):
    dst.mkdir(parents=True, exist_ok=True)
    for m, det in enumerate((217, 187, 143, 52, 34, 222)):
        cell = Cell([9, 9, 0], m, 2)
        for _ in range(9):
            cell.add(0)
        for t in (1, 2):
            for _ in range(4 + m):
                cell.add(t)
            cell.add(t, [2 - t] * 3, (2,))
        cell.write(dst / f'diag{m}.txt', 81 * (8 + m), det)
    cell = Cell([9, 9, 9], 0, 2)
    for t, count in enumerate((9, 9, 8), 1):
        for _ in range(count):
            cell.add(t)
    cell.add(3, [0, 0, 1], (0, 1))
    cell.add(3, [0, 1, 1], (2,))
    cell.write(dst / 'cross.txt', 729, 66)
    for a, b, counts, det in [(4, 4, (4, 4, 0), 168),
                              (4, 5, (2, 4, 2), 215),
                              (5, 5, (2, 2, 5), 13)]:
        cell = Cell([a, b, 6], 0, 1)
        for t, count in enumerate(counts, 1):
            for _ in range(count):
                cell.add(t)
        cell.write(dst / f'top{a}{b}.txt', a * b * 6, det)


if __name__ == '__main__':
    generate(Path(sys.argv[1]))

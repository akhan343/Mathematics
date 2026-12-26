"""Independently evaluate the two Cubic.Agrees conditions from stored Lean data.

Uses only the Python standard library. All modular products are exact.
This check is external evidence, separate from the Lean inverse checks.
"""
from functools import cache
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / 'lean' / 'SP03'
P = 1009


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def read_table(text, name, size=None):
    pat = rf'\bdef {name} : Array ℕ := #\[([^\]]*)\]'
    entries, = re.findall(pat, text)
    values = [int(x.strip(), 0) for x in entries.split(',')]
    require(size is None or len(values) == size, f'{name} has {len(values)} entries')
    return values


def accumulate(out, weight, terms):
    for pos, value in terms:
        out[pos] = out.get(pos, 0) + weight * value


def nonzero(out):
    return tuple((i, v % P) for i, v in out.items() if v % P)


def verify(test, blocks):
    # Decode the same finite information that enters firstTable and Lists.a3.
    data = (ROOT / 'SymBoundaryData.lean').read_text()
    cols = read_table(data, 'cols', 528)
    idx = read_table(data, 'idx', 1024)
    rem = read_table(data, f'rem{test}', 128)
    pairs = [divmod(word, 32) for word in cols[128:]]
    for i, col in enumerate(cols):
        require(idx[col] == i, 'quadratic lookup')
    words = (ROOT / 'SymBoundaryWords.lean').read_text()
    three = read_table(words.split(f'namespace Test{test}\n')[1].split(f'end Test{test}')[0],
                       'words3', 42)
    retained = {(three[j//64] >> (20*(j % 64))) & 1048575 for j in range(2641)}
    order = lambda i: i or 32
    missing = {32*j+i for i in range(32) for j, (a, _) in enumerate(pairs)
               if order(i) <= order(a) and 32*j+i not in retained}
    require(len(missing) == 643 and len(retained) == 2641, 'cubic partition')

    @cache
    def quadratic(i, j):
        r = idx[32*min(i, j)+max(i, j)]
        if r >= 128:
            return ((r-128, 1),)
        return nonzero({k: -((rem[r] >> (10*k)) & 1023) for k in range(400)})

    @cache
    def coords(i, j):
        a, b = pairs[j]
        if order(i) <= order(a):
            key = 32*j+i
            return ((key, 1),) if key in missing else ()
        out = {}
        for l, weight in quadratic(i, b):
            accumulate(out, weight, coords(a, l))
        return nonzero(out)

    def commutation(source):
        i, j, l = source % 32, source//32 % 32, source//1024 % 32
        out = {}
        for k, weight in quadratic(j, l):
            accumulate(out, weight, coords(i, k))
        for k, weight in quadratic(i, l):
            accumulate(out, -weight, coords(j, k))
        return dict(nonzero(out))

    used = set()
    total = nz = interior = 0
    body = blocks.split(f'namespace Part{test}\n')[1].split(f'end Part{test}')[0]
    for group in range(8):
        columns = read_table(body, f'cols{group}')
        jobs = read_table(body, f'jobs{group}', len(columns))
        rows = read_table(body, f'left{group}', len(columns))
        require(set(columns) <= missing and used.isdisjoint(columns), 'bad block columns')
        used.update(columns)
        interior += len(columns)**2
        for source, row in zip(jobs, rows):
            # Compare sparse dictionaries on the entire 643-element index set,
            # including columns outside this particular block.
            expected = {}
            for j, key in enumerate(columns):
                accumulate(expected, 1, [(key, (row >> (10*j)) & 1023)])
            actual = commutation(source)
            require(actual == dict(nonzero(expected)),
                    f'test {test} block {group} source {source} coefficient mismatch')
            total += len(missing)
            nz += len(actual)
    require(used == missing and total == 643**2, 'coverage')
    require(interior == 52779, 'within-block count')
    print(('ordinary', 'mixed')[test], total, 'coefficients agree,', nz, 'nonzero,',
          interior, 'inside blocks,', total - interior, 'outside blocks')


if __name__ == '__main__':
    stored = (ROOT / 'SymBlockData.lean').read_text()
    for t in range(2):
        verify(t, stored)

"""Replay sparse binary witnesses independently from the Lean source data.

Use --pivots file.jsonl to export the selected ambient masks of each minor.
All columns are kept, in the source group order. The determinant is 1 mod 2.
"""

import argparse
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def integers(text):
    require(re.fullmatch(r'\[(?:0x[0-9a-f]+(?:,0x[0-9a-f]+)*)?\]', text),
            'expected an array of hex literals')
    return [int(value, 16) for value in text[1:-1].split(',') if value]


def field(text, name):
    values = re.findall(re.escape(name) + r'([^\n]*)', text)
    require(len(values) == 1, f'expected exactly one {name!r} field')
    return values[0]


def unpack(word, n):
    result = []
    while word:
        word, m = divmod(word, 1 << n)
        result.append(m)
    return tuple(result)


def orbit_cases(root):
    # The independent tree checker supplies the exact required keys.
    from orbit_audit import routes
    keys = routes(root/'certificates/orbits', False)
    for i, (p, n, blocks) in enumerate(keys):
        first = i - i % 10
        path = root/f'lean/TR31/Binary/Leaves{first:04d}.lean'
        body = path.read_text().split(f'namespace Leaf{i:04d}\n')
        require(len(body) == 2, f'bad namespace at {path}')
        body = body[1].split(f'end Leaf{i:04d}\n')[0]
        masks = integers(field(body, f'binaryGroups% {n} '))
        require(tuple(unpack(x, n) for x in masks) == tuple(blocks), f'wrong groups in {path}')
        maps = integers(field(body, 'binaryMaps% '))
        yield f'leaf-{i:04d}', p, n, blocks, maps


def direct_cases(root):
    for p, high in [(4, 26), (5, 20), (6, 18), (7, 17), (8, 17)]:
        for n in range(max(9, 2*p), high+1):
            if comb(n, p) < 6000:
                path = root/f'lean/TR31/Direct/P{p}N{n}.lean'
            else:
                path = root/f'certificates/direct-binary/P{p}N{n}.txt'
            body = path.read_text()
            T = integers(field(body, 'private def T : List ℕ := '))
            X = integers(field(body, 'private def X : List ℕ := '))
            maps = integers(field(body, 'directMaps% '))
            base = (1 << p)-1
            ball = {base}
            for i in range(p):
                for j in range(p, n):
                    ball.add(base - (1 << i) + (1 << j))
            require(T == sorted(ball), f'wrong tangent in {path}')
            m, r = divmod(comb(n, p), len(T))
            require(len(X) == r and set(X) <= ball, f'wrong last block in {path}')
            require(len(maps) == m+1, f'wrong frame count in {path}')
            yield f'direct-{p}-{n}', p, n, [T]*m + [X], maps


def decode(word, n):
    vectors = []
    for _ in range(n):
        support = set()
        for _ in range(3):
            word, idx = divmod(word, 256)
            if idx:
                require(idx <= n, 'vector coordinate outside ambient space')
                support.symmetric_difference_update({1 << (idx-1)})
        vectors.append(support)
    require(not word, 'unused high bits in linear substitution')
    return vectors


def expand(mask, vectors):
    # Multiply sparse exterior polynomials. Equal terms cancel in pairs.
    terms = {0}
    for j, support in enumerate(vectors):
        if (mask >> j) & 1:
            result = set()
            for e in support:
                result.symmetric_difference_update(t | e for t in terms if not t & e)
            terms = result
    return terms


def rank_minor(p, n, blocks, maps):
    require(len(blocks) == len(maps), 'group count mismatch')
    require(0 < p <= n, 'invalid dimensions')
    rows = [sum(1 << j for j in I) for I in combinations(range(n), p)]
    address = {a: i for i, a in enumerate(rows)}
    pivots = [0]*len(rows)
    selected = []
    for block, word in zip(blocks, maps):
        vectors = decode(word, n)
        for a in block:
            require(a in address, 'invalid exterior coordinate')
            column = sum(1 << address[t] for t in expand(a, vectors))
            while column:
                pos = column.bit_length()-1
                if pivots[pos] == 0:
                    selected.append(rows[pos])
                    pivots[pos] = column
                    break
                column ^= pivots[pos]
            else:
                raise ValueError(f'dependent column at position {len(selected)}')
    return selected


def check_all(args, stream):
    total = 0
    for source in (orbit_cases, direct_cases):
        if args.only and source.__name__ != args.only+'_cases':
            continue
        for label, p, n, blocks, maps in source(args.root):
            if args.case and label not in args.case:
                continue
            piv = rank_minor(p, n, blocks, maps)
            print('OK', label, 'p', p, 'n', n, 'order', len(piv), 'det_mod_2', 1, flush=True)
            if stream:
                print(json.dumps([label, p, n, piv]), file=stream)
            total += 1
    expected = len(set(args.case)) if args.case else {None: 1087, 'direct': 42, 'orbit': 1045}[args.only]
    require(total == expected, 'incomplete inventory')
    print('Verified', total, 'binary certificates')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path('.'))
    parser.add_argument('--only', choices=('direct', 'orbit'))
    parser.add_argument('--case', action='append', help='e.g. direct-4-9 or leaf-0000')
    parser.add_argument('--pivots', type=Path)
    args = parser.parse_args()
    require(__debug__, 'the tree auditor needs Python assertions enabled')
    if args.pivots:
        with args.pivots.open('w') as stream:
            check_all(args, stream)
    else:
        check_all(args, None)


if __name__ == '__main__':
    main()

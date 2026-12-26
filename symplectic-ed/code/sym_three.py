"""Rank-three SP03 leading directions with neither side J-stable.

Run from the workspace root with python3 -B symplectic-ed/code/sym_three.py.
See SYM_THREE.md for the geometric hypotheses behind each test.
"""
from itertools import combinations, combinations_with_replacement, product
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

import flint
import numpy as np

from sym_place_rank import (DATA, array, grades, matrix, minor_pencil,
                            p, profile, prolong, require, setup)
from sym_three_spectral import exact_product, verify


def halves(basis):
    top = (basis[:, :4] + 469*basis[:, 4:]) % p
    bottom = (basis[:, :4] - 469*basis[:, 4:]) % p
    return np.concatenate((top, bottom), axis=1)


def gram(basis, pairs):
    return np.array([((basis[i].T @ basis[j]) if i == j else
                     basis[i].T @ basis[j] + basis[j].T @ basis[i]).ravel()
                     for i, j in pairs]).T % p


def first_degrees(one, path):
    basis, tags, pairs, quad = setup()
    color = [q & (2 if one else 10) for q in tags]
    require(sorted(set(color)) == ([0, 2] if one else [0, 2, 8, 10]), 'sectors')
    both = halves(halves(basis).transpose(0, 2, 1)).transpose(0, 2, 1)
    ones = [(i,) for i in range(32)]
    q2 = minor_pencil(both, pairs, ones, both, 2)
    blocks = [quad, gram(basis, pairs)]
    if one:
        blocks.append(gram(basis.transpose(0, 2, 1), pairs))
        ids = [i for i, t in enumerate(combinations(range(8), 2)) if max(t) < 4]
        blocks.append(q2[:, ids].reshape(len(pairs), -1).T)
    m = matrix(np.concatenate(blocks))
    q, k = m.rref()
    q = array(q)[:k]
    free, _ = profile(q)
    words2 = [pairs[i] for i in free]
    require(len(words2) == (243 if one else 417) and words2[-1] == (0, 0), 'quadratics')
    print('degree 2', len(words2), flush=True)
    triples = list(combinations(range(8), 3))
    targets = [56*i+j for i, row in enumerate(triples) for j in range(56)
               if min(row) >= 4 or max(row) < 4]
    cols3 = list(combinations_with_replacement(range(32), 3))[::-1]
    col3 = grades(cols3, color)
    words3, normal, minors3 = [], {}, []
    for c in sorted(set(color)):
        cols = [cols3[i] for i in np.flatnonzero(col3 == c)]
        r = prolong(q, pairs, cols, color, c)
        extra = minor_pencil(both, cols, pairs, q2, 3).reshape(len(cols), -1).T
        if not one:
            r = np.concatenate((r, extra[targets]))
        free, table = profile(r)
        del r
        words3 += [cols[i] for i in free]
        if c == 0:
            require(words3[-1] == (0, 0, 0), 'trivial cubic word')
        normal.update(zip(cols, table))
        minors3.append(exact_product(extra, table))
    require(len(words3) == (552 if one else 2354), 'cubics')
    print('degree 3', len(words3), flush=True)
    export(path, both, color, words2, words3, normal, np.concatenate(minors3, axis=1), one)


def export(path, both, color, words2, words3, normal, minors, one):
    def ints(data):
        np.array(data, dtype=np.int32).tofile(stream)

    def shorts(data):
        np.array(data, dtype=np.uint16).tofile(stream)

    with open(path, 'wb') as stream:
        # Position 32 is unused in the 33-slot multiplication routine.
        ints([*color, 0])
        ints([len(words2), len(words3)])
        ids = {w: k for k, w in enumerate(words2)}
        ints([[color[i] ^ color[j], i, j] for i, j in words2])
        ints([[color[i] ^ color[j] ^ color[k], i, ids[j, k]] for i, j, k in words3])
        for i in range(33):
            for j, k in words2:
                a = normal[tuple(sorted((i % 32, j, k)))]
                shorts(a if i < 32 else np.zeros_like(a))
        shorts(both)
        shorts(minors)
        triples = list(combinations(range(8), 3))
        q4 = list(combinations(range(8), 4))
        tasks = []
        for row, col in product(q4, repeat=2):
            if sum(t < 4 for t in row) != (1 if one else 2):
                continue
            task = []
            for j in range(4):
                minor = 56*triples.index(row[1:]) + triples.index(col[:j]+col[j+1:])
                task.extend([row[0]*8+col[j], minor])
            tasks.append(task)
        ints([len(tasks)])
        ints(tasks)


def run():
    print(sys.version.split()[0], platform.system(), platform.machine(), 'NumPy', np.__version__,
          'python-flint', flint.__version__, flush=True)
    require(p == 1009 and (469**2+1) % p == 0, 'field')
    require(DATA['marked'] == (1, 5, 12, 70, 23, 68, 83, 37, 7, 11), 'datum')
    print('prime', p, 'datum', DATA['marked'], flush=True)
    with TemporaryDirectory() as tmp:
        compiler = os.getenv('CXX', 'c++')
        print(subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], flush=True)
        src = Path(__file__).with_suffix('.cpp')
        libs = ['-framework', 'Accelerate'] if sys.platform == 'darwin' else ['-lblas']
        exe = Path(tmp)/'rank'
        path = Path(tmp)/'source'
        table = Path(tmp)/'result'
        subprocess.run([compiler, '-O3', '-std=c++17', str(src), *libs, '-o', str(exe)], check=True)
        for one in (True, False):
            print('projection ranks', (1, 3) if one else (2, 2), flush=True)
            first_degrees(one, path)
            r = subprocess.run([str(exe), str(path), '6' if one else '8', str(table)],
                               check=True, text=True, stdout=subprocess.PIPE)
            sizes = [int(l.split()[-1]) for l in r.stdout.splitlines() if l.startswith('degree ')]
            require(sizes == ([481, 464, 464] if one else [5180, 5589, 5472, 5472, 5472]),
                    'higher degree bounds')
            print('from degree 4', sizes, flush=True)
            verify(table, one)


if __name__ == '__main__':
    run()

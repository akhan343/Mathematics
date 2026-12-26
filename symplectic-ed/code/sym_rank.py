"""Exact homogeneous rank tests on the SP03 symmetric family.

Run with python-flint, a C++17 compiler and CBLAS (Accelerate on macOS).
The default is the degree-five filtered test, not an affine length test.
"""
from itertools import combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import io
import os
import platform
import resource
import subprocess
import sys

import flint
from filtered import frame, M, p, require

HERE = Path(__file__).resolve().parent
MASK = 26
DATA = {
    'control': (*range(1, 9), 0, 0),
    'trial': (*range(1, 9), 10, 13),
    'marked': (1, 5, 12, 70, 23, 68, 83, 37, 7, 11),
    'single': (1, 5, 12, 70, 23, 68, 83, 37, 7, 0),
}


def slice_basis(data, simple=False):
    d = M(8, 8, p)
    for i in range(8):
        d[i, i] = data[i]
    for i in range(2):
        d[3, i] = d[i, 3] = data[8+i]
    # Test the linear chart against all left and right orbit directions.
    orbit = []
    for i, j in product(range(4), repeat=2):
        a = M(8, 8, p)
        for k, l in [(i, j), (i+4, j+4), (i, j+4), (j, i+4)]:
            a[k, l] += 1
            a[l, k] -= 1
        orbit.extend([(a*d).entries(), (d*a).entries()])
    o = M(orbit, p)
    mat, tags = frame()
    b = M([x.entries() for x in mat], p)
    if simple:
        forms = []
        for i in range(8):
            a = M(8, 8, p)
            a[i, i] = 1
            forms.append(a.entries())
        for i in range(4):
            for j in range(i+1, 4):
                for q, t in product(range(2), (1, -1)):
                    a = M(8, 8, p)
                    a[i, j+4*q] = 1
                    a[j+4*q, i] = t
                    forms.append(a.entries())
        b = M(forms, p)
    # The simple chart takes sums and differences of the top entries.
    # The control chart lifts the old basis along the orbit constraints.
    g = b*b.transpose() if not simple else M([[int(i==j) for j in range(32)] for i in range(32)], p)
    require(g.rank() == o.rank() == 32, 'slice rank')
    q = (M(orbit+b.tolist(), p).inv()*M(M(32, 32, p).tolist()+g.tolist(), p)).transpose()
    require(q.rank() == 32 and (o*q.transpose()).rank() == 0, 'chart')
    basis = [M(8, 8, row, p) for row in q.tolist()]
    mask = MASK if data[9] else 27 if data[8] else 31
    weights = [(t >> 1) & mask for t in tags]
    for x, w in zip(basis, weights):
        require(x.transpose() == (-x if w & 16 else x), 'transpose')
        for i, j in product(range(8), repeat=2):
            if x[i, j]:
                s = ((1 << (i % 4)) ^ (1 << (j % 4))) >> 1
                require(w & 15 == (s | (8 if (i ^ j) & 4 else 0)) & mask, 'sign')
    return d, basis, weights


def initial(data, simple=False):
    d, basis, weights = slice_basis(data, simple)
    basis.insert(0, M(8, 8, p))
    weights.insert(0, 0)
    jmat = M(8, 8, p)
    for i in range(8):
        jmat[i, i ^ 4] = 1 if i < 4 else -1

    def f(x, z):
        a = (z*d-x).transpose()*x*jmat
        return x.transpose()*jmat*x - z*z*jmat + a + a.transpose()

    cols = list(combinations_with_replacement(range(33), 2))[::-1]

    def coefficients(b):
        sq = [f(x, int(i == 0)) for i, x in enumerate(b)]
        return M([(sq[i] if i == j else f(b[i]+b[j], int(i == 0))-sq[i]-sq[j]).entries()
                  for i, j in cols], p).transpose().tolist()

    m = M(coefficients(basis)+coefficients([x.transpose() for x in basis]), p)
    r, n = m.rref()
    require(n == 95, 'quadratic rank')
    piv = {next(k for k in range(len(cols)) if r[i, k]): i for i in range(n)}
    free = {k: l for l, k in enumerate(k for k in range(len(cols)) if k not in piv)}
    colors = [weights[i] ^ weights[j] for i, j in cols]
    out = io.StringIO()
    print(33, len(free), file=out)
    print(*weights, file=out)
    print(*(colors[k] for k in free), file=out)
    for i, j in product(range(33), repeat=2):
        k = cols.index(tuple(sorted((i, j))))
        if k in free:
            print(1, free[k], 1, file=out)
        else:
            v = [(l, -int(r[piv[k], t]) % p) for t, l in free.items() if r[piv[k], t]]
            require(all(colors[t] == colors[k] for t in free if r[piv[k], t]), 'grading')
            print(len(v), *(a for pair in v for a in pair), file=out)
    return out.getvalue()


def build(tmp):
    cxx = os.getenv('CXX', 'c++')
    print(subprocess.check_output([cxx, '--version'], text=True).splitlines()[0], flush=True)
    libs = ['-framework', 'Accelerate'] if sys.platform == 'darwin' else ['-lblas']
    exe = tmp/'sym_rank'
    subprocess.run([cxx, '-std=c++17', '-O3', str(HERE/'sym_rank.cpp'), *libs, '-o', str(exe)],
                   check=True)
    return exe


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample', choices=DATA, default='marked')
    parser.add_argument('--degree', type=int, choices=[4, 5, 6], default=5)
    parser.add_argument('--color', type=int, help='last degree only, -1 for every block')
    args = parser.parse_args()
    data = DATA[args.sample]
    color = args.color if args.color is not None else MASK if data[9] else -1
    print(sys.version.split()[0], platform.system(), platform.machine(), 'flint', flint.__version__)
    print('p', p, 'diagonal, marks', *data, 'degree', args.degree, 'last color', color, flush=True)
    tables = initial(data)
    with TemporaryDirectory() as td:
        exe = build(Path(td))
        subprocess.run([str(exe), str(args.degree), str(color)], input=tables, text=True, check=True)
    print('maxrss of children', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

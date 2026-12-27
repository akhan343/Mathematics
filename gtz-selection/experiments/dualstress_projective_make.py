"""Optional discovery of the certificates in dualstress_projective_data.py.

NumPy and SciPy supply approximate LP solutions. We reconstruct the active
linear systems over the rationals and run every integer test before writing.
Usage from the repository: python3 -IB experiments/dualstress_projective_make.py
The output file is replaced only after all sixty verifications succeed.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dualstress_projective import E, orders, expressions, rows, audit_cone


def monomials(n):
    for indices in combinations_with_replacement(range(6), n):
        yield ''.join(map(str, indices)), sum(E[i] for i in indices)


def matrix(p, forms):
    q, r, dD, dS = rows(p, forms)
    values, indices, starts, labels = [], [], [0], []
    dim = 0
    blocks = []

    def append_column(col):
        for key, number in col:
            values.append(number)
            indices.append(key)
        starts.append(len(values))

    for n, ds in ((7, dD), (3, dS)):
        pos = {k: i+dim for i, (_, k) in enumerate(monomials(n))}
        blocks.append((pos, ds))
        dim += len(pos)
        for d, fs, first in ((2, q, 0), (4, r, len(q))):
            if n < d:
                continue
            for name, m in monomials(n-d):
                for t, f in enumerate(fs):
                    if min(f.values()) >= 0:
                        continue
                    labels.append((n, first+t, name))
                    append_column((pos[k+m], a) for k, a in f.items())
    for sign in (1, -1):
        for j in range(6):
            append_column((pos[k], sign*a) for pos, ds in blocks for k, a in ds[j].items())
    shape = (dim, len(labels)+12)
    return csc_matrix((values, indices, starts), shape=shape, dtype=float), labels


def recover(A, b, x):
    """Exact sparse elimination on the proposed positive columns and tight rows."""
    keep = np.flatnonzero(x > 1e-10)
    C = A[:, keep].tocsr()
    slack = b-C@x[keep]
    active = np.flatnonzero((np.abs(slack) < 1e-6) & (np.diff(C.indptr) > 0))
    system = []
    for i in active:
        left, right = C.indptr[i:i+2]
        row = {int(j): Fraction(int(v))
               for j, v in zip(C.indices[left:right], C.data[left:right])}
        if b[i]:
            row[-1] = Fraction(int(b[i]))
        system.append(row)
    pivots = {}
    for row in sorted(system, key=len):
        while True:
            key = next((i for i in pivots if i in row), None)
            if key is None:
                break
            a = row[key]
            for k, v in pivots[key].items():
                row[k] = row.get(k, 0)-a*v
                if not row[k]:
                    del row[k]
        if not row:
            continue
        if set(row) == {-1}:
            return None
        j = max((k for k in row if k >= 0), key=lambda k: abs(float(row[k])))
        z = row[j]
        pivots[j] = {i: v/z for i, v in row.items()}
    vals = {-1: Fraction(-1)}
    for j, t in enumerate(keep):
        if j not in pivots:
            vals[j] = Fraction(float(x[t])).limit_denominator(10**8)
    for j, row in reversed(pivots.items()):
        vals[j] = -sum(v*vals[k] for k, v in row.items() if k != j)
    if min(vals[j] for j in range(len(keep))) < 0:
        return None
    den = lcm(*(v.denominator for v in vals.values()))
    return {int(t): int(den*vals[j]) for j, t in enumerate(keep) if vals[j]}


def solve(p, forms):
    A, labels = matrix(p, forms)
    b = np.zeros(A.shape[0])
    b[0] = -1
    for penalty in (1, 10, .01, 10000):
        c = np.ones(A.shape[1])
        c[-12:] = penalty
        sol = linprog(c, A_ub=A, b_ub=b, method="highs")
        if not sol.success:
            continue
        v = recover(A, b, sol.x)
        if v is None:
            continue
        base = len(labels)
        direction = tuple(v.get(base+6+j, 0)-v.get(base+j, 0) for j in range(6))
        parts = {3: [], 7: []}
        for k, a in v.items():
            if k < base:
                n, i, mon = labels[k]
                parts[n].append((i, mon, a))
        data = direction, parts[7], parts[3]
        try:
            audit_cone(p, data, forms)
        except ArithmeticError:
            continue
        return data
    raise ArithmeticError(("No exact certificate found", p))


def run():
    forms = expressions()
    out = ['"""Integer directional derivative certificates. See dualstress_projective.py."""',
           'CERTIFICATES = {']
    for p in orders():
        name = ''.join(map(str, p))
        direction, d, s = solve(p, forms)
        print(name, len(d), len(s), flush=True)
        out.append(f'    "{name}": (')
        out.append(f'        {direction!r},')
        for terms in (d, s):
            out.append('        [')
            out.extend(f'            {term!r},' for term in terms)
            out.append('        ],')
        out.append('    ),')
    out.append('}')
    Path(__file__).with_name('dualstress_projective_data.py').write_text('\n'.join(out)+'\n')


if __name__ == "__main__":
    run()

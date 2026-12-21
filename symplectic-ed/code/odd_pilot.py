"""Exact odd Macaulay ranks at small cutoffs. Specializations only.
The ten-coordinate data use the diagonal of CutTen.lean and two nonzero marks.
"""
from argparse import ArgumentParser
import itertools
from math import comb
import platform
import resource
import sys
import time

import flint
import sympy as sp

from sparse import equations, linear_slice, require
from check_sparse import terms


def matrix(m, compress):
    u, x, system = equations(m, thin="ten" if m == 4 else False)
    diag = {2: [1, 2, 3, 4], 3: [1, 5, 12, 70, 23, 68],
            4: [1, 5, 12, 70, 23, 68, 83, 37]}[m]
    spec = {u[i, i]: v for i, v in enumerate(diag)}
    if m == 4:
        spec.update({u[3, 0]: 7, u[3, 1]: 11})
    sub = {}
    if compress:
        linear, _, _ = linear_slice(m, u, x)
        v = next(iter(sp.linsolve(linear.xreplace(spec), list(x))))
        sub = {i: j for i, j in zip(x, v) if i != j}
    y = [k for k in x if k not in sub]
    isolated = min(2, m-1)
    def parity(i, j):
        return (i % m == isolated) != (j % m == isolated)
    sign = {x[i, j]: int(parity(i, j)) for i in range(2*m) for j in range(2*m)}
    for k, val in sub.items():
        require(all(sign[k] == sign[z] for z in val.free_symbols), "mixed linear pivot")
    w = [sign[k] for k in y]
    out = []
    for i, j in itertools.product(range(2*m), repeat=2):
        p = terms(sp.expand(system[i, j].xreplace(spec).xreplace(sub)), y)
        require(all(sum(w[k] for k in t) % 2 == parity(i,j) for t in p), "parity")
        if p:
            out.append((p, parity(i, j)))
    print("m", m, "diagonal", diag, "marks", [7,11] if m == 4 else [], "compressed",
          compress, "variables", len(w), "odd", sum(w), flush=True)
    return out, w


def compute(m, compress, hmax):
    start = time.monotonic()
    system, w = matrix(m, compress)
    o = sum(w)
    def odd(d):
        return sum(comb(o+i-1, i)*comb(len(w)-o+d-i, d-i) for i in range(1,d+1,2))
    piv = {}
    counts = []
    for h in range(hmax+1):
        for t in itertools.combinations_with_replacement(range(len(w)), h):
            parity = sum(w[k] for k in t) % 2
            for p, s in system:
                if parity == s:
                    continue
                row = {tuple(sorted(t+a)): c for a, c in p.items()}
                while row:
                    l = max(row, key=lambda k: (len(k), k))
                    c = row[l]
                    if l not in piv:
                        piv[l] = {j: v/c for j, v in row.items()}
                        break
                    for j, v in piv[l].items():
                        b = row.get(j, 0)-c*v
                        if b:
                            row[j] = b
                        else:
                            del row[j]
        row = [odd(d)-sum(len(t)<=d for t in piv) for d in range(hmax+3)]
        counts.append(row)
        print("h", h, "odd rows rank", len(piv), "gains d=0,...,", row[:h+3],
              "seconds", round(time.monotonic()-start,3), flush=True)
    return counts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=1, help='rank-four multiplier cutoff')
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('the rank-four regression checks require --limit at least one')
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__,
          "sympy", sp.__version__)
    print("Exact rational, deterministic. No root enumeration.")
    g = compute(2, True, 5)
    require(g[3][3] == g[5][1] == 4, "odd rank-two increment")
    print("Equal gains in the reduced specialized rank-two algebra at d=1,h=3.")
    a = compute(4, False, args.limit)
    require(a[1][:4] == [0, 18, 540, 21380], "raw rational gains")
    if args.limit >= 2:
        require(a[2][:5] == [0, 18, 540, 8970, 340070], "rational fourth-degree check")
    print("No generic count inferred from the specialized data.")
    print("elapsed",time.monotonic()-start,"peak rss (Darwin bytes, Linux KiB)",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

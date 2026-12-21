"""Modular lower bound on ranks of filtered relations. No ED count."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
from itertools import combinations_with_replacement
from math import comb
import platform
import resource
import sys
import time

import flint
from flint import nmod_mat as M

p = 1009


def require(e, why):
    if not e:
        raise ArithmeticError(why)


def frame():
    matrices, weights = [], []
    for i in range(8):
        u = M(8, 8, p)
        u[i, i] = 1
        matrices.append(u)
        weights.append(0)
    for i in range(4):
        for j in range(i+1, 4):
            for q in range(2):
                for t in (1, -1):
                    a, b = j+4*q, j+4*(1-q)
                    x, y = (1-2*q)*(b+1-t*(i+5)), t*(i+1)-(a+1)
                    u = M(8, 8, p)
                    u[i, a], u[a, i] = x, t*x
                    u[i+4, b], u[b, i+4] = y, t*y
                    matrices.append(u)
                    weights.append((1<<i) ^ (1<<j) ^ (q<<4) ^ ((t<0)<<5))
    # Independently verify that these form a basis of the sliced space.
    orbit = []
    d = M(8, 8, p)
    for i in range(8):
        d[i, i] = i+1
    for i in range(4):
        for j in range(4):
            a = M(8, 8, p)
            for k, l in [(i,j), (i+4,j+4), (i,j+4), (j,i+4)]:
                a[k,l] += 1
                a[l,k] -= 1
            orbit.extend([(a*d).entries(), (d*a).entries()])
    b = M([x.entries() for x in matrices], p)
    require(b.rank() == M(orbit,p).rank() == 32, "linear rank")
    require(M(orbit,p)*b.transpose() == M(32,32,p), "orbit")
    return matrices, weights


def forms(basis):
    rows = [{} for _ in range(64)]
    j = M(8,8,p)
    for i in range(4):
        j[i,i+4], j[i+4,i] = 1, -1
    for i, x in enumerate(basis):
        for k, y in enumerate(basis[:i+1]):
            a, b = x.transpose()*j*y, x.transpose()*y
            if i != k:
                a, b = a-a.transpose(), b+b.transpose()
            b = b*j
            for l, z in enumerate((a-b-b.transpose()).entries()):
                if z:
                    rows[l][k, i] = int(z)
    return rows


def deg_rank(rows, weights, degree):
    def weight(t):
        w = 0
        for i in t:
            w ^= weights[i]
        return w
    columns = defaultdict(list)
    causes = defaultdict(list)
    for t in combinations_with_replacement(range(32), degree):
        columns[weight(t)].append(t)
    for f in rows:
        if not f:
            continue
        w = weight(next(iter(f)))
        require(all(weight(t) == w for t in f), "mixed characters")
        for v in combinations_with_replacement(range(32), degree-2):
            causes[w ^ weight(v)].append((f, v))
    lead = []
    clean = []
    for w, cols in sorted(columns.items()):
        cols.sort(key=lambda x: x[::-1])
        ids = {t: i for i, t in enumerate(cols)}
        mat = M(len(causes[w]), len(cols), p)
        for i, (f, v) in enumerate(causes[w]):
            for t, b in f.items():
                mat[i, ids[tuple(sorted(t+v))]] = b
        echelon, rank = mat.rref()
        k = 0
        for i in range(rank):
            while not echelon[i, k]:
                k += 1
            lead.append(cols[k])
            if degree == 2:
                clean.append({t: int(echelon[i,l]) for l, t in enumerate(cols) if echelon[i,l]})
            k += 1
    print("degree", degree, "rank", len(lead), "free", comb(31+degree,degree)-len(lead),
          "seconds", time.monotonic()-start, flush=True)
    return lead, clean


def initial():
    b, weights = frame()
    rows = forms(b)+forms([x.transpose() for x in b])
    cols = list(combinations_with_replacement(range(32), 2))
    r = M([[row.get(t,0) for t in cols] for row in rows],p).rank()
    split = []
    for f in rows:
        g = defaultdict(dict)
        for (i,j),a in f.items():
            g[weights[i]^weights[j]][i,j] = a
        split.extend(g.values())
    lead, clean = deg_rank(split, weights, 2)
    require(r == len(lead), "projection enlarged span")
    return clean, weights, lead


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    print("Prime", p, "diagonal 1,...,8. No random input or root claims.")
    rows, weights, l2 = initial()
    l3, _ = deg_rank(rows, weights, 3)
    l4, _ = deg_rank(rows, weights, 4)
    l5 = {tuple(sorted(t+(i,))) for t in l4 for i in range(32)}
    rank = len(l2)+len(l3)+len(l4)
    print("rank through degree four", rank, "filtered upper bound", comb(36,4)-rank)
    print("distinct leading products",len(l5),"degree five filtered upper bound",comb(37,5)-rank-len(l5))
    # Bits record leading monomials in the ordinary combinations iterator,
    # even though elimination uses the order on reversed tuples.
    def pack(d, lead):
        s = set(lead)
        mask = bytearray((comb(31+d,d)+7)//8)
        for i,t in enumerate(combinations_with_replacement(range(32),d)):
            if t in s:
                mask[i//8] |= 1 << (i%8)
        return mask.hex()
    packed = {str(i): pack(i,l) for i,l in enumerate([l2,l3,l4],2)}
    path = Path(__file__).resolve().parents[1]/"certificates"/"filtered.json"
    data = json.dumps(dict(prime=p,diagonal=list(range(1,9)),pivots=packed,
                            products=len(l5)),sort_keys=True,indent=1)+"\n"
    if sys.argv[1:] == ["--generate"]:
        path.write_text(data)
    require(path.read_text() == data, "certificate mismatch")
    print("sha256", hashlib.sha256(data.encode()).hexdigest())
    print("seconds", time.monotonic()-start,"maxrss (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

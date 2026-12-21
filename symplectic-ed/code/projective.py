"""Projective test at the integer point of CutTen. Graded multiplication tables.

The last two linear forms are imposed only after constructing the algebra.
Run the independent direct Macaulay check in check_projective.py separately."""
from collections import defaultdict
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


D = [1, 5, 12, 70, 23, 68, 83, 37]
marks = [(3, 0), (3, 1)]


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
                    x, y = (1-2*q)*(D[b]-t*D[i+4]), t*D[i]-D[a]
                    u = M(8, 8, p)
                    u[i, a], u[a, i] = x, t*x
                    u[i+4, b], u[b, i+4] = y, t*y
                    matrices.append(u)
                    weights.append((1<<i) ^ (1<<j) ^ (q<<4) ^ ((t<0)<<5))
    # Independently verify that these form a basis of the sliced space.
    orbit = []
    d = M(8, 8, p)
    for i in range(8):
        d[i, i] = D[i]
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
    require(all(not a[i,i] for a in matrices[8:] for i in range(8)), "diagonal")
    return matrices[8:], weights[8:]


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
    for t in combinations_with_replacement(range(24), degree):
        columns[weight(t)].append(t)
    for f in rows:
        if not f:
            continue
        w = weight(next(iter(f)))
        require(all(weight(t) == w for t in f), "mixed characters")
        for v in combinations_with_replacement(range(24), degree-2):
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
    print("degree", degree, "rank", len(lead), "free", comb(23+degree,degree)-len(lead),
          "seconds", time.monotonic()-start, flush=True)
    return lead, clean


def initial():
    b, weights = frame()
    rows = forms(b)+forms([x.transpose() for x in b])
    cols = list(combinations_with_replacement(range(24), 2))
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



def advance(basis,prev,maps,weights):
    """Factor V tensor A[d-1] by commutation on A[d-2], by character."""
    size=len(weights)
    slots=defaultdict(list)
    index={}
    rel=defaultdict(list)
    for i in range(size):
        for k,w in enumerate(basis):
            a=weights[i]^w
            index[i,k]=len(slots[a])
            slots[a].append((i,k))
    for i in range(size):
        for j in range(i):
            for k,t in enumerate(prev):
                rel[t^weights[i]^weights[j]].append((i,j,k))
    new=[]
    results={}
    for a,cols in slots.items():
        n=len(cols)
        m=M(len(rel[a]),n,p)
        for r,(i,j,k) in enumerate(rel[a]):
            for t,v in maps[j,k]:
                m[r,index[i,t]]=v
            for t,v in maps[i,k]:
                m[r,index[j,t]]=-v
        q,rank=m.rref()
        pivot={}
        free={}
        j=0
        for row in range(rank):
            while not q[row,j]:
                j+=1
            pivot[j]=row
            j+=1
        for j,c in enumerate(cols):
            if j not in pivot:
                free[j]=len(new)
                new.append(a)
                results[c]=[(free[j],1)]
        for j,r in pivot.items():
            results[cols[j]]=[(k,-int(q[r,l])) for l,k in free.items() if q[r,l]]
    return new,results

def calculate(rows,w):
    n=len(w)
    m={}
    b=[]
    for a in sorted(set(w[i]^w[j] for i in range(n) for j in range(i+1))):
        cols=[(i,j) for j in range(n) for i in range(j+1) if w[i]^w[j]==a]
        fs=[f for f in rows if next(iter(f)) in cols]
        pivot={min(f,key=lambda t:t[::-1]):f for f in fs}
        free={}
        for t in cols:
            if t not in pivot:
                free[t]=len(b)
                b.append(a)
                m[t]=m[t[::-1]]=[(free[t],1)]
        for t,f in pivot.items():
            m[t]=m[t[::-1]]=[(free[j],-u) for j,u in f.items() if j!=t]
    point_basis, _ = frame()
    require(len(b) == 300-len(rows), "quadratic quotient")
    result = dict(prime=p, diagonal=D, marks=marks, unmarked=[n, len(b)], marked=[])
    old = w
    for d in range(3, 6):
        ob = b
        b,m = advance(b,old,m,w)
        old = ob
        result["unmarked"].append(len(b))
        a = M(len(marks)*len(ob), len(b), p)
        for s,(i,j) in enumerate(marks):
            for k,B in enumerate(point_basis):
                x = int(B[i,j])
                if not x:
                    continue
                for t in range(len(ob)):
                    for u,v in m[k,t]:
                        a[s*len(ob)+t,u] += x*v
        result["marked"].append(len(b)-a.rank())
        print("degree", d, "before", len(b), "after", result["marked"][-1], flush=True)
    require(result["marked"][-1] == 0, "degree five still survives")
    return result


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    print("Exact prime field. Zero-based indices. Deterministic. No root enumeration.")
    rows, w, _ = initial()
    cert = calculate(rows,w)
    print(cert)
    Path(sys.argv[1]).write_text(json.dumps(cert, indent=2)+"\n")
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


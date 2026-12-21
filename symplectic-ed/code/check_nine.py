"""Check the single-mark projective theorem from scratch over the prime field.

No imports from the search, path, or graded table codes. An upper bound
comes from the exact ranks of quartic Macaulay blocks and a space of
relations among products of their cokernels. A univariate certificate
exhibits the directions and tests each obstruction over all extensions.
"""
from collections import defaultdict
from itertools import combinations_with_replacement as words, combinations
from pathlib import Path
import hashlib
import json
import math
import platform
import resource
import sys
import time

import flint
from flint import nmod_mat as M, nmod_poly as Polynomial

p = 1009
n = 32
diagonal = [1,5,12,70,23,68,83,37]
J, D = M(8,8,p), M(8,8,p)
for i, d in enumerate(diagonal):
    J[i, (i+4)%8] = 1 if i < 4 else -1
    D[i, i] = d
D[3, 0] = 7


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def linear(x):
    rows = [x[i,i] for i in range(8)] + [x[3,0]]
    for u, y in [(D, x), (D.transpose(), x.transpose())]:
        b = u.transpose()*y
        a = b-b.transpose()
        rows.extend((a*J+J*a).entries())
    return rows


def quadratic(x):
    rows = []
    for y in [x, x.transpose()]:
        a = y.transpose()*J*y
        b = y.transpose()*y
        rows.extend(a.entries())
        rows.extend((b*J-J*b).entries())
    return rows


def reduce_linear():
    units = []
    for k in reversed(range(64)):
        x = M(8,8,p)
        x[k//8,k%8] = 1
        units.append(x)
    t, rank = M([linear(x) for x in units],p).transpose().rref()
    require(rank == 41, "linear rank")
    pivots = [next(j for j in range(64) if t[i,j]) for i in range(rank)]
    free = [j for j in range(64) if j not in pivots]
    basis, signs = [], []
    for j in free:
        x = units[j]*1
        for i, r in enumerate(pivots):
            if t[i,j]:
                x -= t[i,j]*units[r]
        require(not any(linear(x)), "linear solve")
        colors = [0,1,2,0,4,5,6,4]
        c, = {colors[i]^colors[j] for i in range(8) for j in range(8) if x[i,j]}
        signs.append(c)
        basis.append(x)
    return [63-j for j in free], basis, signs


def color(m, signs):
    k = 0
    for i in m:
        k ^= signs[i]
    return k


def relations(basis, signs):
    square = [quadratic(x) for x in basis]
    terms = list(words(range(len(basis)), 2))
    cols = []
    for i,j in terms:
        if i == j:
            cols.append(square[i])
        else:
            vals = quadratic(basis[i]+basis[j])
            cols.append([v-r-s for v,r,s in zip(vals, square[i], square[j])])
    t, rank = M(cols,p).transpose().rref()
    require(rank == 95, "quadratic rank")
    for i in range(rank):
        row = {s: int(t[i,j]) for j,s in enumerate(terms) if t[i,j]}
        c, = {color(u, signs) for u in row}
        yield c, row


def quartic(basis, signs):
    # Each block of the nullspace gives coordinates on the quotient.
    r = list(relations(basis, signs))
    letters = range(len(basis))
    groups, products = defaultdict(dict), defaultdict(list)
    for u in words(letters, 4):
        block = groups[color(u, signs)]
        block[u] = len(block)
    for u in words(letters, 2):
        for c, row in r:
            products[c ^ color(u, signs)].append((u, row))
    require(set(groups) == set(products), "quadratic characters")
    coordinates = {}
    size = 0
    for c, idx in sorted(groups.items()):
        t = M(len(products[c]), len(idx), p)
        for k,(u,row) in enumerate(products[c]):
            for v,z in row.items():
                t[k,idx[tuple(sorted(u+v))]] = z
        a, h = t.nullspace()
        print("quartic block", c, t.nrows(), t.ncols(), "nullity", h, flush=True)
        for u,j in idx.items():
            coordinates[u] = [(size+l, int(a[j,l])) for l in range(h) if a[j,l]]
        size += h
        del t, a
    require(size == 33 and len(coordinates) == math.comb(26,4), "quartic dimension")
    return coordinates, size


def quintic(q, h, count):
    # Only need a subset of the relations x_i(x_j*u) = x_j(x_i*u).
    blocks = []
    seen = set()
    for u in words(range(count),3):
        v = [q[tuple(sorted((*u,i)))] for i in range(count)]
        if not any(v):
            continue
        for i,j in combinations(range(count),2):
            r = tuple([(i*h+l,z) for l,z in v[j]]+[(j*h+l,-z) for l,z in v[i]])
            if r and r not in seen:
                blocks.append(r)
                seen.add(r)
        if len(blocks) >= 8000:
            t = M(len(blocks), h*count, p)
            for k,row in enumerate(blocks):
                for j,z in row:
                    t[k,j] = z
            rank = t.rank()
            print("quintic products", t.ncols(), "relations", len(blocks),
                  "rank", rank, flush=True)
            if rank == h*count-n:
                return
            blocks = [tuple((k,int(z)) for k,z in enumerate(row) if z)
                      for row in t.rref()[0].table()[:rank]]
            del t
    raise ArithmeticError("no upper certificate")


def block(rows):
    data = []
    for row in rows:
        tables = [a.table() for a in row]
        for j in range(n):
            data.append([v for a in tables for v in a[j]])
    return M(data,p)


def kernel(w):
    # Z has four free rows. Impose symmetry of WZ and WJZ, then
    # commutation of WZ with J on its first four columns.
    rows = []
    zero = M(n,n,p)
    for y in (w, [[-row[k+4] for k in range(4)] for row in w]):
        for i,j in combinations(range(8),2):
            rows.append([y[j][k] if l == i else -y[i][k] if l == j else zero
                         for k in range(4) for l in range(8)])
    for i in range(8):
        for j in range(4):
            rows.append([(1 if i<4 else -1)*w[(i+4)%8][k] if l == j else
                         w[i][k] if l == j+4 else zero for k in range(4) for l in range(8)])
    mat = block(rows)
    rank = mat.rank()
    print("chart linear system", mat.nrows(), mat.ncols(), "rank", rank, flush=True)
    require(rank == mat.ncols() == 32*n, "linear kernel")


def verify(cert, free):
    require((cert["prime"],cert["diagonal"],cert["mark"]) == (p,diagonal,[3,0,7]),
            "wrong datum")
    f = Polynomial(cert["polynomial"],p)
    require(f.degree() == n and f.gcd(f.derivative()).degree() == 0, "squarefree degree")
    require(len(cert["matrix"]) == 64 and all(len(v) == n for v in cert["matrix"]), "shape")
    roots = [Polynomial(v,p) % f for v in cert["matrix"]]
    def vec(z):
        return [int(z[i]) for i in range(n)]
    t = Polynomial([0,1],p)
    unit = Polynomial([1],p)
    def op(z):
        return M([vec(z*(t**i)%f) for i in range(n)],p).transpose()
    def form(u):
        z = unit
        for i in u:
            z = (z*roots[free[i]])%f
        return z
    h = M([vec(form(u)) for u in words(range(len(free)),4)],p)
    print("quartic evaluation rank",h.rank(),"modulus factors",
          [(q.degree(),m) for q,m in f.factor()[1]],flush=True)
    require(h.rank() == n, "separation or nonzero directions")
    # Direct substitution over the quotient in its faithful regular representation.
    w = [[op(roots[8*i+j]) for j in range(8)] for i in range(8)]
    z = [[w[j][i] for j in range(8)] for i in range(8)]
    require(all(w[i][i].rank() == 0 for i in range(8)) and w[3][0].rank() == 0, "support")
    def scalar(a):
        return block([[op(unit*int(a[i,j])) for j in range(8)] for i in range(8)])
    x,y,d,j = block(w),block(z),scalar(D),scalar(J)
    for u,v,b in [(x,y,d),(y,x,d.transpose())]:
        a = b.transpose()*u-v*b
        require((a*j+j*a).rank() == 0, "orbit")
        require((v*j*u).rank() == (v*u).rank() == 0, "isotropy and Gram")
    r = block([row[:4] for row in w[:4]]).rank()
    s = (x*d.transpose()*x).rank()
    print("top minor rank", r, "cubic rank", s, flush=True)
    require(r == s == n*4, "top block or WD^tW")
    # With zero Gram form each component has rank at most four.
    kernel(w)
    kernel(z)


if __name__ == "__main__":
    start = time.monotonic()
    print(platform.platform(), sys.version.split()[0], "python-flint", flint.__version__,
          "exact F_1009, deterministic")
    path = Path(__file__).resolve().parents[1]/"certificates"/"nine.json"
    print("sha256",hashlib.sha256(path.read_bytes()).hexdigest())
    free,basis,signs = reduce_linear()
    verify(json.loads(path.read_text()), free)
    q,h = quartic(basis, signs)
    quintic(q,h,len(basis))
    print("32 distinct projective directions, complete. Both chart tests pass.")
    print("No affine ED count inferred.")
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

"""Recompute the rank-three certificates by polarizing the original matrices.

python3 code/triangle.py
All intermediates except the resource measurements are exact. The proof of
transfer and the identities over C are in SP03.Triangle*, independent of this
program. No primes, matrices, or rows are chosen at random.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import platform
import re
import resource
import sys
import time

import flint
from flint import nmod_mat as Mat

p = 1009
half = pow(2, -1, p)
data = [1, 5, 12, 70, 23, 68]
lean = Path(__file__).resolve().parents[1] / "lean" / "SP03"


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def basis():
    # Index -7 is the homogenizer. Indices -6,...,-1 are the diagonal.
    # Index 4*e+2*h+t selects the edge e and colour (h,t).
    yield Mat(6, 6, p)
    for i in range(6):
        x = Mat(6, 6, p)
        x[i, i] = 1
        yield x
    for e, h, t in product(range(3), range(2), (1, -1)):
        i, j = (e + 1) % 3, (e + 2) % 3
        a, b = j + 3*h, j + 3*(1-h)
        u = (1-2*h)*(data[b] - t*data[i+3])
        v = t*data[i] - data[a]
        x = Mat(6, 6, p)
        x[i,a], x[a,i] = u, t*u
        x[i+3,b], x[b,i+3] = v, t*v
        yield x


def equations(x, z):
    J, D = Mat(6, 6, p), Mat(6, 6, p)
    for i in range(6):
        J[i, (i+3) % 6] = 1 if i < 3 else -1
        D[i,i] = data[i]

    def raw(y):
        t = (z*D-y).transpose()*y*J
        return y.transpose()*J*y-z*z*J, t+t.transpose()

    S, T = raw(x)
    U, V = raw(x.transpose())
    out = defaultdict(list)
    for e in range(3):
        i, j = (e + 1) % 3, (e + 2) % 3
        for h, t in product(range(2), repeat=2):
            a, b, s = j + 3*h, j + 3*(1-h), 1-2*t
            out[4+4*e+2*h+t].extend([S[i,b]+s*U[i,b], S[i+3,a]+s*U[i+3,a],
                                      T[i,b]+s*V[i,b]])
        for t, s in enumerate((1, -1)):
            out[t].extend([S[e,e+3]+s*U[e,e+3], T[e,e+3]+s*V[e,e+3]])
            out[2+t].append(T[e,e]+s*V[e,e])
    return out


def polarize():
    B = list(basis())
    F = [equations(x, int(i == 0)) for i, x in enumerate(B)]
    R = {k: [{} for _ in rows] for k, rows in F[0].items()}
    for i, j in combinations_with_replacement(range(len(B)), 2):
        G = F[i] if i == j else equations(B[i]+B[j], int(i == 0))
        for k, rows in G.items():
            for n, a in enumerate(rows):
                if i != j:
                    a -= F[i][k][n] + F[j][k][n]
                c = int(a)*half % p
                if c:
                    R[k][n][i-7, j-7] = c
    return R


def patterns():
    for a, b in product(range(4), repeat=2):
        yield [[a], [b+4], [(a ^ b)+8]], 0
    for g, a, b in product((2, 3), range(2), range(2)):
        yield [[i, i ^ g] for i in (a, b+4, (a ^ b)+8)], g
    yield [list(range(i, i+4)) for i in (0, 4, 8)], 1


def check_array(file, name, fmt, M):
    src = (lean / ("Triangle"+file+".lean")).read_text()
    body = src.split("def "+name+" :", 1)[1].split("\n\n", 1)[0]
    rows = re.findall(r"\("+fmt+r" ([0-9 ]+)\)", body)
    values = [[int(t) for t in row.split()] for row in rows]
    require(Mat(values, p) == M, (file, name, "inverse mismatch"))


def search(R, S, g):
    active = sum(S, [])
    if g:
        pairs = [(i, i ^ g) for i in active if i < (i ^ g)]
        A = Mat([[r.get(pair, 0) for pair in pairs] for r in R[g]], p)
        V, nullity = A.nullspace()
        require(nullity == 1 and all(V[i,0] for i in range(len(pairs))), "products")
        factors = {a: V[i,0]/V[0,0] for i, pair in enumerate(pairs) for a in pair}
        if g == 1:
            for j in range(6):
                A[0,j] = int(j == 0)
            check_array("Pin", "invPairs", "tab", A.inv())
        terms = [u for u in product(*S) if u[0] ^ u[1] ^ u[2] == 12+g]
    else:
        factors = dict.fromkeys(active, 1)
        terms = active
    n = 6 + len(terms)
    pins = 1 if g >= 2 else 2
    # Each row starts with the homogenizer coefficient.
    A = [[0] + [int(i == j) for j in range(n)] for i in range(pins)]
    for i in active:
        for f in R[4+i]:
            row = [0]*(n+1)
            for (x, y), coeff in f.items():
                if x < 0:
                    require(y == i, "linear term")
                    row[7+x] = int(factors[i]*coeff)
                elif x in active and y in active:
                    term = tuple(sorted([x, y, i ^ g])) if g else i
                    row[7+terms.index(term)] = coeff
            A.append(row)
    W = Mat([row[1:] for row in A[:n]], p).inv()
    Z = -W*Mat([[row[0]] for row in A[:n]], p)
    require(Mat([row[1:] for row in A[pins:]], p).rank() == n-pins, "dimension")
    if g == 0:
        check_array("Table", "L"+str(4*S[0][0]+S[1][0]-4), "nine", W)
    elif g == 1:
        check_array("FullCount", "fullL", "big", W)
    elif S[0][0] == 0 and S[1][0] == 4 and g == 2:
        check_array("Unique", "L", "ten", W)
        require([int(factors[i]) for i in (0,4,8)] == [1,949,923], "ratios")

    def evaluate(s, t, z):
        a = [z] + [int(W[j,0]*s+(W[j,1]*t if pins == 2 else 0)+Z[j,0]*z)
                   for j in range(n)]
        sq = {}
        for i in active:
            if not g:
                j, k = [x for x in active if x != i]
                sq[i] = a[7+terms.index(j)]*a[7+terms.index(k)]
            else:
                u = next(u for u in terms if i in u)
                v = tuple(x ^ g if x != i else i for x in u)
                j, k = [x for x in u if x != i]
                sq[i] = int(a[7+terms.index(u)]*a[7+terms.index(v)]/(factors[j]*factors[k]))
        return Mat([[sum(c*(a[7+i]*a[7+j] if i < 0 else sq.get(i, 0))
                         for (i, j), c in f.items())] for f in R[0]], p)

    a, c, f = evaluate(1,0,0), evaluate(0,1,0), evaluate(0,0,1)
    d = evaluate(1,0,1)-a-f
    tag = [S[0][0], S[1][0]-4, g]
    if pins == 1:
        require(not a[0,0] and d[0,0], "mixed test")
        print(tag, "n", n, "squared and linear", int(a[0,0]), int(d[0,0]))
        return
    b, e = evaluate(1,1,0)-a-c, evaluate(0,1,1)-c-f
    delta = b[0,0]*c[1,0]-b[1,0]*c[0,0]
    A, B, C, D = [c[0,0]*k[1,0]-c[1,0]*k[0,0] for k in (a,d,e,f)]
    guard = A*C**2 + B*C*delta + D*delta**2
    require(delta and guard, "elimination")
    print(tag, "n", n, "delta and guard", int(delta), int(guard))


def main():
    start = time.monotonic()
    print("Python", sys.version.split()[0], "python-flint", flint.__version__, platform.system())
    print("F", p, "diagonal", data)
    R = polarize()
    count = 0
    for i in range(12):
        rows = R[4+i]
        cols = sorted({u for f in rows for u in f if u[0] >= 0})
        require(len(cols) == 4, "number of coupling columns")
        for subset in combinations(cols, 3):
            require(Mat([[f.get(t, 0) for t in subset] for f in rows], p).det(), "minor")
            count += 1
    print("nonzero minors", count)
    print("labels [edge0, edge1, product shift], colour = 2*h+t")
    for S, g in patterns():
        search(R, S, g)
    print("Verified 19 stored inverse matrices. Characteristic-zero argument in TriangleTotal.")
    print("elapsed seconds %.3f" % (time.monotonic()-start))
    print("peak process RSS in platform units", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

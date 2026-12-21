"""Check the degree-four pivot certificate and the degree-five consequence.

This implementation uses the split equations, obtains the slices by
nullspace computation, and discovers blocks from the incidence graph.
The conclusions concern filtered dimensions only.
"""
import hashlib
from itertools import combinations_with_replacement as monomials
import json
from math import comb
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import nmod_mat as Mat


def check(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


p = 1009


def slice_basis():
    unit = Mat(8,8,p)
    for i in range(4):
        unit[i,i+4], unit[i+4,i] = 1,-1
    diag = Mat(8,8,p)
    for i in range(8):
        diag[i,i] = i+1
    generators = []
    for i in range(4):
        for j in range(i,4):
            if i < j:
                a = Mat(8,8,p)
                a[i,j],a[j,i],a[i+4,j+4],a[j+4,i+4] = 1,-1,1,-1
                generators.append(a)
            a = Mat(8,8,p)
            for r,s in {(i,j),(j,i)}:
                a[r,s+4],a[s+4,r] = 1,-1
            generators.append(a)
    for g in generators:
        check(g*unit == unit*g and g == -g.transpose(), "generator")
    orbit = Mat([(g*diag).entries() for g in generators]+
                [(diag*g).entries() for g in generators], p)
    basis = []
    for i in range(8):
        a = Mat(8,8,p)
        a[i,i] = 1
        basis.append(a)
    for i in range(4):
        for j in range(i+1,4):
            for flip in [0,1]:
                for sign in [1,-1]:
                    cols = []
                    for half in range(2):
                        a = Mat(8,8,p)
                        r,s = i+4*half,j+4*(half^flip)
                        a[r,s],a[s,r] = 1,sign
                        cols.append(a)
                    tiny = Mat([a.entries() for a in cols], p).transpose()
                    ker, nullity = (orbit*tiny).nullspace()
                    check(nullity == 1, "two-variable solve")
                    basis.append(cols[0]*ker[0,0]+cols[1]*ker[1,0])
    b = Mat([a.entries() for a in basis],p)
    check(orbit.rank() == b.rank() == 32 and orbit*b.transpose() == Mat(32,32,p), "slice")
    return unit,basis


def leading_equations():
    j, basis = slice_basis()

    def evaluate(x):
        out = []
        for y in (x,x.transpose()):
            a = y.transpose()*j*y
            b = y.transpose()*y*j
            sym = b+b.transpose()
            for i in range(8):
                for k in range(i,8):
                    out.append(sym[i,k])
                    if i != k:
                        out.append(a[i,k])
        return out

    square = [evaluate(x) for x in basis]
    cols = list(monomials(range(32),2))
    tests = []
    for i,k in cols:
        if i == k:
            tests.append(square[i])
        else:
            tests.append([a-b-c for a,b,c in zip(evaluate(basis[i]+basis[k]),square[i],square[k])])
    rows, rank = Mat(tests,p).transpose().rref()
    check(rank == 95,"number of quadrics")
    return [{v: int(rows[i,t]) for t,v in enumerate(cols) if rows[i,t]} for i in range(rank)]


def echelon(rows, degree):
    # Components of the graph joining monomials occurring in the same row.
    cols = list(monomials(range(32),degree))
    cols.sort(key=lambda v: v[::-1])
    ids = {t:i for i,t in enumerate(cols)}
    parent = list(range(len(cols)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    multiples = []
    for v in monomials(range(32),degree-2):
        for r in rows:
            w = {ids[tuple(sorted(v+t))]: c for t,c in r.items()}
            a = root(next(iter(w)))
            for k in w:
                parent[root(k)] = a
            multiples.append(w)
    groups, units = {}, {}
    for i in range(len(cols)):
        groups.setdefault(root(i),[]).append(i)
    for w in multiples:
        units.setdefault(root(next(iter(w))),[]).append(w)
    ans = set()
    for u, data in units.items():
        index = {t:k for k,t in enumerate(groups[u])}
        m = Mat(len(data),len(index),p)
        for i,r in enumerate(data):
            for t,c in r.items():
                m[i,index[t]] = c
        m,n = m.rref()
        k = 0
        for i in range(n):
            while not m[i,k]:
                k += 1
            ans.add(cols[groups[u][k]])
            k += 1
    return ans


def run():
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    data = (Path(__file__).resolve().parents[1]/"certificates"/"filtered.json").read_bytes()
    cert = json.loads(data)
    check(cert["prime"] == p and cert["diagonal"] == list(range(1,9)), "inputs")
    print("sha256",hashlib.sha256(data).hexdigest())
    rows = leading_equations()
    rank = 0
    for d in (2,3,4):
        bits = int.from_bytes(bytes.fromhex(cert["pivots"][str(d)]), "little")
        piv = {t for k,t in enumerate(monomials(range(32),d)) if bits >> k & 1}
        check(len(piv) == bits.bit_count() and echelon(rows,d) == piv,"pivots")
        rank += len(piv)
        print("checked",d,len(piv),"pivots, elapsed seconds",time.monotonic()-start,flush=True)
    uncovered = sum(all(t[:i]+t[i+1:] not in piv for i in range(5))
                    for t in monomials(range(32),5))
    check(comb(36,5)-uncovered == cert["products"],"quintic products")
    print("upper bounds on filtered dimensions",comb(36,4)-rank,comb(36,4)-rank+uncovered)
    check((comb(36,4)-rank,uncovered) == (15195,32833),"filtered bounds")
    print("No completeness assertion. No random input or numerical roots.")
    print("seconds",time.monotonic()-start,"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    run()

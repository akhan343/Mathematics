"""Exact rank of the odd multiplier-degree-two row space over Q(U_S).

Compute the first syzygies separately in both signs. Their ranks are checked
over the rational function field and after specialization. At the second
stage we need only the specialized rows and the liftable syzygies. The two
rank bounds coincide. This proves a truncated matrix rank, not the ED degree.
"""
from itertools import combinations_with_replacement as multisets
from math import isqrt
import platform
import resource
import sys
import time

import flint
import sympy

from odd_pilot import matrix
from odd_scores import generate
from sparse import require
from windows import insert as polynomial_insert

P = 1009


def first_symbolic(blocks):
    # Uses separate alternating and symmetric entries. The row basis change
    # from F to these entries has inverse over Z[1/2], and respects the sign.
    sign, polys = generate(blocks)
    bases = [{}, {}]
    for d in (0, 1):
        for t in multisets(range(len(sign)), d):
            for f, b in polys:
                row = {}
                for exponent, c in f.items():
                    a = list(exponent)
                    for j in t:
                        a[j] += 1
                    row[tuple(a)] = c
                polynomial_insert(bases[(b+sum(sign[j] for j in t)) % 2], row)
    print("Q(U_S) ranks at multiplier degree one, even/odd", list(map(len, bases)))
    return list(map(len, bases))


def sub(row, pivot, c):
    for j, v in pivot.items():
        w = (row.get(j, 0)-c*v) % P
        if w:
            row[j] = w
        else:
            row.pop(j, None)


def norm(row, inv):
    return {j: v*inv % P for j, v in row.items()}


def add(piv, row, witness=None):
    # At each step witness is the coefficient vector of the current row.
    # A dependence has a new unit coordinate at the last input row.
    while row:
        t = max(row, key=lambda x: (len(x), x))
        c = row[t]
        if t not in piv:
            inv = pow(c, -1, P)
            piv[t] = (norm(row,inv), norm(witness,inv) if witness is not None else None)
            return False
        a, b = piv[t]
        sub(row, a, c)
        if witness is not None:
            sub(witness, b, c)
    return True


def rows(eqs, w, h, only_odd=False):
    for d in range(h+1):
        for t in multisets(range(len(w)), d):
            parity = sum(w[k] for k in t) % 2
            for i, (f, s) in enumerate(eqs):
                if only_odd and s == parity:
                    continue
                yield (parity+s) % 2, t+(i,), {tuple(sorted(t+b)): c for b, c in f.items()}


def first_kernel(eqs, w):
    piv, ker = [{}, {}], [[], []]
    for s, slot, row in rows(eqs,w,1):
        r = {slot: 1}
        if add(piv[s], row, r):
            # Check the identity directly against the input polynomials.
            v = {}
            for t, c in r.items():
                f = eqs[t[-1]][0]
                sub(v, {tuple(sorted(t[:-1]+b)): a for b, a in f.items()}, c)
            require(not v, "false first syzygy")
            ker[s].append(r)
    print("modular ranks and kernel sizes",list(map(len,piv)),list(map(len,ker)))
    return list(map(len,piv)), ker


def lifted_bound(eqs, w, ker):
    # The slot (t,i) stands for X^t F_i. Lifting an element of the first
    # kernel commutes with multiplying it by any single variable.
    piv = {}
    for s, basis in enumerate(ker):
        for k in range(-1, len(w)):
            if (0 if k == -1 else w[k]) == s:
                continue
            for rel in basis:
                row = {tuple(sorted(x[:-1]+(k,)))+(x[-1],):c for x,c in rel.items()} if k != -1 else dict(rel)
                add(piv, row)
    print("rank of products and inclusions", len(piv))
    for i, (f, si) in enumerate(eqs):
        for j, (g, sj) in enumerate(eqs):
            if si or not sj:
                continue
            # F_i e_j - F_j e_i, defined over the full polynomial base.
            r = {x+(j,): c for x,c in f.items()}
            r.update({x+(i,): -c % P for x,c in g.items()})
            add(piv, r)
    print("including opposite-sign Koszul rows", len(piv))
    return len(piv)


def run(m, expected_ranks, expected_total):
    require(all(P % i for i in range(2,isqrt(P)+1)), "prime")
    generic = first_symbolic(2 if m == 2 else None)
    pol, sign = matrix(m, False)
    require(len(pol)==4*m*m and len(sign)==4*m*m, "raw presentation")
    require(all(c.denominator == 1 for f, _ in pol for c in f.values()), "integral equations")
    eqs = [({x: int(c) % P for x,c in f.items() if int(c) % P}, s) for f,s in pol]
    ranks, ker = first_kernel(eqs, sign)
    require(ranks == generic == expected_ranks, "first kernels may fail to lift")
    k = lifted_bound(eqs, sign, ker)
    piv = {}
    count = 0
    for _, _, row in rows(eqs, sign, 2, only_odd=True):
        add(piv, row)
        count += 1
    print("multiplier degree two, rows",count,"generic rank lower/upper",len(piv),count-k)
    require(len(piv) == count-k == expected_total, "gap between bounds")
    r = sum(len(x)==4 for x in piv)
    if m == 4:
        require(r == 48420, "top projection")
    print("rank of the projection to degree four modulo the prime",r)
    print("No ED degree concluded.")


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0],platform.system(),"python-flint",flint.__version__,
          "sympy",sympy.__version__)
    print("p",P,"no random input, exact arithmetic, no root enumeration")
    run(2,[134,132],1114)
    run(4,[2156,1884],62714)
    print("seconds",round(time.monotonic()-start,3),"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


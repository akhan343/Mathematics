"""Odd Macaulay increments over Q(the ten independent entries) from OddFour.lean.
With --blocks m use the two full independent blocks of ranks 1 and m-1 instead.
The finite cutoffs in the regression run are insufficient to give the degree.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import platform
import resource
import sys
import time

import flint
from flint import fmpz_mpoly_ctx
import sympy as sp

from sparse import require, sparse_data
from systems import mat, original
from windows import insert


def generate(blocks):
    m = blocks or 4
    n = 2*m
    i0 = 0 if blocks else 2
    sign = [int((i % m == i0) != (j % m == i0)) for i in range(n) for j in range(n)]
    x = mat("x", n)
    if blocks:
        u = mat("u", n)
        for i in range(n*n):
            if sign[i]:
                u[i] = 0
    else:
        u = sparse_data(m, thin="ten")
    require(all(not u[i] for i,b in enumerate(sign) if b), "datum")
    t = [q for q in u if q]
    print("rank",m,"indeterminates",list(map(str,t)),"negative variables",sum(sign))
    ctx = fmpz_mpoly_ctx.get(tuple(map(str,t)))
    eq = []
    # Symmetric and skew pieces have the same sign for each transposed pair.
    # The change from their sum to separate equations is invertible in Q.
    for p in original(u,x):
        row = {e:ctx.from_dict({j:int(b) for j,b in sp.Poly(a,*t).terms()})
               for e,a in sp.Poly(p,*x).terms()}
        signs = {sum(v*z for v,z in zip(sign,e)) % 2 for e in row}
        require(len(signs) == 1,"sign")
        eq.append((row, signs.pop()))
    require(len(eq) == n*n, "equation count")
    return sign, eq


def compute(blocks, limit):
    sign, eq = generate(blocks)
    n = len(sign)
    o = sum(sign)
    def size(d):
        return sum(comb(o+i-1, i)*comb(n-o+d-i,d-i) for i in range(1,d+1,2))
    piv, history, used = {}, [], 0
    # Intern repeated exponent tuples before elimination.
    exponents = {}
    for h in range(limit+1):
        for t in combinations_with_replacement(range(n),h):
            s = sum(sign[j] for j in t) % 2
            for p,b in eq:
                if b == s:
                    continue
                row = {}
                for e,c in p.items():
                    a = list(e)
                    for j in t:
                        a[j] += 1
                    key = tuple(a)
                    row[exponents.setdefault(key,key)] = c
                insert(piv,row)
                used += 1
                if used % 5000 == 0:
                    print('processed',used,'rank',len(piv),'maxrss',
                          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        # Distinct highest terms give a basis adapted to the ordinary degree filtration.
        hist = Counter(sum(t) for t in piv)
        gains = [size(d)-sum(hist[i] for i in range(d+1)) for d in range(h+3)]
        print("h",h,"shape",used,size(h+2),"rank",len(piv),"gains",gains,flush=True)
        if h >= 2:
            for d in range(len(history[h-2])-2):
                if history[h-2][d+2] == gains[d]:
                    print("equal gains at d,h",d,h-2,"odd dimension",gains[d])
                    if not blocks:
                        print("degree by the ten-entry test",2176+2*gains[d])
                    return history+[gains]
        history.append(gains)
    print("No equality at the tested cutoffs. No generic count concluded.")
    return history


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--blocks", type=int, help="ambient symplectic rank, at least 2")
    cli.add_argument("--limit", type=int, default=1, help="highest multiplier degree")
    args = cli.parse_args()
    if args.limit < 0 or args.blocks is not None and args.blocks < 2:
        cli.error("nonnegative cutoff and rank at least two required")
    print(sys.version.split()[0],platform.system(),"python-flint",flint.__version__,
          "sympy",sp.__version__)
    print("Polynomial arithmetic, deterministic, no root enumeration.")
    start=time.monotonic()
    g=compute(args.blocks,args.limit)
    print("seconds",round(time.monotonic()-start,3),
          "maxrss (Darwin bytes, Linux KiB)",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

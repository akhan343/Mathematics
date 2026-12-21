"""Check the two-plane count using signed weight lists and simple poles.

This program uses the singleton chart implementation in flags.py. It
does not read the coefficient tables, residue program or generating functions.
The interleaving simplification is shared with the proof in the manuscript.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod
from time import perf_counter
import resource
from flint import fmpq as Q
from flags import bases


def plane_records(weights):
    out = defaultdict(list)
    for (a, b), nodes, ordinary, extra in bases(len(weights), 2, weights):
        active = [block for _, block in nodes if block]
        if not active:
            continue
        gaps, prev = list(extra), 0
        for h, _ in nodes:
            gaps.append(h-prev)
            prev = h
        for p, q in [(a,b), (b,a)]:
            if len(active) == 2:
                i = 3 if active[0][0] == p else 4
            elif len(active[0]) == 2:
                i = 2
            else:
                i = 0 if active[0][0] == p else 1
            out[p,q].append((i, ordinary, len(gaps), prod(gaps)))

    @cache
    def get(a, b, s):
        row = [Q(0)] * 5
        for i, ordinary, order, den in out[a,b]:
            row[i] += (-s)**order * prod(1-s/l for l in ordinary) / den
        # Direct check of the pivot elimination even when s equals a weight.
        rem = [z for z in weights if z not in (abs(a),abs(b))]
        def r(w):
            return 1-s/w
        N = prod(r(w+t*z) for w,t,z in product([a,b], [-1,1], rem))
        R = 0 if a*b > 0 else prod(r(w-z) if w>0 else r(w+z)
                                   for w,z in product([a,b], rem))
        J = -s/(a+b)*(N-R)
        u = b-a
        A = -s*(N*r(a+b)/(2*a)+J/u)
        B = -s*(N*r(a+b)/(2*b)-J/u)
        assert row == [A, B, J*r(u)*r(-u), -A*s/(2*u), B*s/(2*u)]
        return row
    return out, get


def pivot_table(s, u, v):
    # At a+c=s, the increasing orders start from z=s. The signed shifts
    # u and v are the differences of the ordered plane weights.
    f,g,h = s+u, s+v, s+u+v

    def four(B,C,D,X,Y,Z):
        return B*C*D+(s-X)*(C*D+(s-Y)*(D+s-Z))

    def two(z,p,q):
        return four(z+p,z+q,z+p+q,z+p,z,z+p+q)

    def split(z,p,q):
        def step(i,j):
            return four(z+i,z+j,z+i+j,z,z+i,z+j)
        return (q*step(p,q)-p*step(q,p))/(q-p)

    return [[f*g*h, s*f*h, s*f*h, (s+v)*f*h, (s-v)*f*h],
            [s*g*h, s*f*g, s*s*g, (s+v)*s*g, (s-v)*s*g],
            [s*g*h, s*s*f, four(g,f,h,h,f,g), two(s,u,v), two(g,u,-v)],
            [(s+u)*g*h, (s+u)*s*f, two(s,v,u), split(s,u,v), split(g,u,-v)],
            [(s-u)*g*h, (s-u)*s*f, two(f,v,-u), split(f,-u,v), split(h,-u,-v)]]


def evaluate(m):
    L, left = plane_records([Q(k+1) for k in range(m)])
    R, right = plane_records([Q((2*m+1)*(k+1)) for k in range(m)])
    total = Q(0)
    for a,b in L:
        for c,d in R:
            s, u, v = a+c, b-a, d-c
            w, z = left(a,b,s), right(c,d,s)
            # For each pair of planes each of the four poles occurs once.
            h = sum(x*sum(y*k for y,k in zip(z,row))
                    for x,row in zip(w,pivot_table(s,u,v)))
            total += h/(u*v*(u+v))
    left.cache_clear()
    right.cache_clear()
    assert 3*total == -2*m*(m-1)*(8*m*m-32*m+35)
    E = 2*m*(4*(m-1)**2-2*(m-1))-total
    assert 3*E == 2*m*(m-1)*(8*m*m-20*m+17)
    print(f"two-plane poles m={m} terms={len(L)*len(R)} B={total} E={E}",flush=True)


if __name__ == "__main__":
    start = perf_counter()
    for m in range(2,9):
        evaluate(m)
    print("elapsed seconds %.2f, peak RSS %d (Darwin bytes, Linux KiB)" %
          (perf_counter()-start, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))

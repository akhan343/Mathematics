"""Check the quartic induction independently from the choice of rounding rules.

Here a recipe is just a supplier of candidate integers at FINITELY many inputs.
The infinite families are DEFINED by interpolation. No extrapolation or
assertions in mixed.py are trusted. Input is a replay log with full metadata
or --dry for a list of required hypotheses (no determinant check in that mode).
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb
from pathlib import Path
import mixed as recipe

if not __debug__:
    raise RuntimeError("Run without -O")
K = 16384
needed = set()
seen = set()
zero = (0,0,0)


def M(n):
    return comb(n,4)


def demand(n, groups, order):
    assert order >= 0 and all(min(g) >= 0 for g in groups)
    needed.add((n,groups,order))


def load(log):
    for line in log.read_text().splitlines():
        ok, path, *fields = line.split()
        assert ok == "OK"
        d = dict(w.split("=") for w in fields)
        assert int(d["p"]) == 4 and 1 <= int(d["det"]) <= 250
        n = int(d["n"])
        blocks = tuple(map(int,d["h"].split(",")))
        h = sum(w!=0 for w in blocks)
        assert blocks == (8,)*min(3,h)+((n-24,) if h==4 else (0,)*(4-h))
        counts = tuple(map(int,d["groups"].split(",")))
        assert len(counts)==15 and not any(counts[3*h+3:])
        groups = tuple(counts[i:i+3] for i in range(0,3*h+3,3))
        assert sum(counts)==int(d["planes"])
        seen.add((n,groups,int(d["order"])))


def sub(a,b):
    assert len(a) == len(b)
    return tuple(x-y for x,y in zip(a,b))


def residual(parent, trace):
    """Solve the ordinary gluing rule for the required right-hand side."""
    g, u = parent
    f, v = trace
    assert len(g) == len(f)
    return tuple(sub(x,y) for x,y in zip(g,f))+(f[0],), u-v


def differences(seq):
    while seq:
        yield seq[0]
        seq = [b-a for a,b in zip(seq,seq[1:])]


def polynomial(values,t):
    return sum(a*comb(t,j) for j,a in enumerate(differences(values)))


# Define a cubic pair of counts on each of the eight rays. Only values
# of A and C at 0..31 enter this definition.
initial = [[(recipe.A(8*i+r),recipe.C(8*i+r),0) for i in range(4)]
           for r in range(8)]


@lru_cache(64)
def trace(n):
    return (tuple(polynomial(z,n//8) for z in zip(*initial[n%8])),), M(n)


def level(n,h):
    return trace(n) if h==0 else residual(level(n,h-1),level(n-8,h-1))


def check_trace():
    # The first three steps begin at different residues. Each higher
    # order witness beyond the seeds is obtained by the residual rule.
    for h,first in enumerate((8,16,17,24)):
        for n in range(first,first+8):
            demand(n,*level(n,h))
    # At h=4, order and all entries of the counts are constant on each
    # progression, by fourth differences of M and third differences of
    # cubic counts. This case is padded with unused coordinates.
    top = level(32,4)
    for n in range(32,40):
        assert level(n,4)==top
    demand(32,*top)


def B(n,kind):
    if kind==0:
        x,y,a = recipe.B1(n)
        rank = M(n)-M(n-8)
    else:
        (g,),r = trace(n-8)
        a,y,z = g
        assert z==0
        points = recipe.ordinary(n,kind)
        x = points-a-y
        rank = (M(n) if kind>0 else points*(4*n-15))-r
    return ((x,0,y),(a,0,0)),rank


def C(n,kind):
    if kind!=2:
        return residual(B(n,kind),B(n-8,0))
    x,y,a,b,c = recipe.C1(n)
    return ((x,0,y),(a,0,0),(b,0,c)),M(n)-2*M(n-8)+M(n-16)


def D(n,kind):
    return residual(C(n,kind),C(n-8,2))


def endpoint(n):
    l = recipe.ordinary(n,-1)
    u = recipe.ordinary(n,1)
    return (l, u, l+1-u, M(n)-l*(4*n-15), u*(4*n-15)-M(n))


def pack(a,b,c,d,e):
    return ((a,0,0),(b,0,c),(d,0,e))


def layer(free,plan):
    """Add a finite sequence of h=4 residuals, with the prescribed new tag."""
    width,rank = 0,0
    sums = [0]*5
    for w,v,times in plan:
        assert w in (2,4) and times>=0
        demand(24+w,(zero,*pack(*v),free),512*w)
        for j in range(5):
            sums[j] += times*v[j]
        rank += 512*w*times
        width += w*times
    return width, rank, pack(*sums)


def propose(q,u,vec,k,times):
    for v in recipe.partition(vec,k):
        # Propose a width, then check the matching replay record.
        a,b,c,d,e = v
        w = (32*(a+b+d)+24*(c+e))//(512-4*q-3*u)
        yield w,v,times


def scalarize(groups):
    return tuple(v for g in groups for v in g)


def loss(cap,target):
    # Only old tags are pruned. A tagged full frame uses at most
    # 8*4 columns and a tagged carrier at most 8*3.
    return sum(max(x-y,0)*w for x,y,w in
               zip(scalarize(cap),scalarize(target),(32,8,24)*3))


def prove_D(n,kind):
    groups, order = D(n,kind)
    free, *tags = groups
    assert len(tags)==3 and min(scalarize(groups))>=0 and order>=0
    q,z,u = free
    assert z==0
    _,_,gap,short = recipe.normalize(n,kind)
    start = 24+n%2
    seed = recipe.base(n%2,q,u,gap)
    # A lower bound at the seed, checked against the replay log.
    seed_rank = min(M(start)-3*M(start-8)+3*M(start-16)-M(start-24),
                    (4*start-15)*q+(3*start-4)*u
                    +32*(seed[0]+seed[1]+seed[3])+24*(seed[2]+seed[4]))
    demand(start,(free,*pack(*seed)),seed_rank)
    t = max(0,(n-160)//8)
    step = (64-q-3*u//4,recipe.T(n),recipe.U(n),recipe.T(n),recipe.U(n))
    extra = tuple(a-b-t*c for a,b,c in zip(short,seed,step))
    w,r,g = layer(free,propose(q,u,extra,(n-start-8*t)//2,1))
    sw,sr,sg = layer(free,propose(q,u,step,4,1))
    assert w+start+8*t==n and sw==8
    cap = tuple(tuple(a+b+t*c for a,b,c in zip(x,y,z))
                for x,y,z in zip(pack(*seed),g,sg))
    assert seed_rank+r+t*sr-loss(cap,tags)>=order
    if n<64:
        return
    # Define counts of the three primitive schedules B1, C1 and ordinary
    # by cubic interpolation on n+K*t starting at 48, 56, 64 respectively.
    # In D only B1(n-8), B1(n-16), C1(n-8), etc. occur. Our four samples
    # therefore specify one consistent interpolation for each schedule.
    # Counts have degree <=3. Orders have degree <=4, since only the
    # ordinary lower order uses a product with d(n). Its fourth-shift
    # value must use the cubic extrapolant. Check consistency explicitly.
    for j in (-1,1):
        values = [recipe.ordinary(n+i*K,j) for i in range(5)]
        assert tuple(differences(values))[4]==0
    (nextgroups,nextorder) = D(n+K,kind)
    change = sub(scalarize(nextgroups),scalarize(groups))
    inc = nextorder-order
    assert nextgroups[0]==free and min(change)>=0 and inc>=0
    # Every remaining coefficient above degree one is zero.
    for i in (2,3,4):
        gi,ri = D(n+i*K,kind)
        if i<4:
            assert sub(scalarize(gi),scalarize(groups))==tuple(i*x for x in change)
        assert ri-order==i*inc
    sgK = tuple(tuple(x*(K//8) for x in g) for g in sg)
    required = tuple(sub(y,x) for x,y in zip(tags,nextgroups[1:]))
    assert sr*(K//8)-loss(sgK,required)>=inc


def main():
    ap = ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--log",type=Path)
    group.add_argument("--dry",action="store_true")
    args = ap.parse_args()
    if args.log:
        load(args.log)
    check_trace()
    # The first 16 and 8 auxiliary rays recur one period later inside
    # the ordinary strip. Their last count samples are fifth values.
    for f,start in ((recipe.B1,48),(recipe.C1,56)):
        for m in range(start,64):
            for seq in zip(*(f(m+i*K) for i in range(5))):
                assert tuple(differences(seq))[4]==0
    for n in range(16,24):
        for kind in (-1,0,1):
            demand(n,*B(n,kind))
    for n in range(24,32):
        for kind in (-1,0,1,2):
            demand(n,*C(n,kind))
    for n in range(16,64+K):
        if n<64:
            assert min(endpoint(n))>=0
        else:
            for seq in zip(*(endpoint(n+i*K) for i in range(5))):
                assert min(differences(seq))>=0
        if n>=32:
            for kind in (-1,0,1,2):
                prove_D(n,kind)
    print("Checked",4*(32+K),"three-block transfers and",K,"infinite progressions")
    print("Unique required minors",len(needed))
    if args.log:
        assert seen==needed, (len(needed-seen),len(seen-needed))
        print("Every hypothesis matches a replayed minor")
    else:
        print("Dry run only. Determinants are hypotheses.")


if __name__=="__main__":
    main()

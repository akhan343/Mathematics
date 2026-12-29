"""Quartic mixed interpolation. Run at the project root.

python3 code/mixed.py --jobs > build/mixed-jobs.txt
python3 code/mixed.py --discover build/mixed > build/mixed-discovery.log
python3 code/mixed.py --verify build/replay > build/mixed-replay.log

This module derives an inventory of sufficient rank tests using exact
arithmetic. The C++ checker establishes each listed minor independently
of the search. See notes/general-investigation.md for the proof.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
from subprocess import run

if not __debug__:
    raise RuntimeError("The arithmetic checks use assertions. Run without -O.")

PERIOD = 16384
STEPS = PERIOD // 8
ROOT = Path("certificates/mixed")


def M(n):
    return comb(n, 4)


def D(n):
    return 4*n-15


def E(n):
    return 3*n-4


def delta(f, n, h=1):
    """Backward difference with step 8."""
    return sum((-1)**j * comb(h, j) * f(n-8*j) for j in range(h+1))


def R(h, n):
    return delta(M, n, h)


def integer(x):
    assert int(x) == x
    return int(x)


@cache
def P(n):
    return (M(n) - F(1155, 2048)) / D(n)


def Z(n):
    r = n % 8
    return (F((3+24*(r % 2)) * (n//8-1), 16)
            + F([1197,969,261,225,477,633,309,657][r], 512))


@cache
def A(n):
    return integer(P(n) - F(n-3, 3)*Z(n) - F(385, 2048))


@cache
def C(n):
    return integer(4*P(n)-Z(n)-4*A(n))


@cache
def X(n):
    return P(n)-A(n-8)-C(n-8)


def Y(n):
    return C(n-8)


def T(n):
    return 5 if n % 2 else 29


def U(n):
    return 36 if n % 2 else 4


def ordinary(n, s):
    assert s in (-1, 1)
    if n < 32:
        return (M(n)+(s == 1)*(D(n)-1))//D(n)
    return int(P(n)) + (s == 1)


@cache
def B1(n):
    """A square one-cut auxiliary problem. Order is full, carrier, A."""
    if n == 16:
        return 26, 5, 8
    if n == 17:
        return 30, 8, 9
    if n == 27:
        return 90, 56, 31
    y, x = Y(n), round(X(n))
    radius = 16*(n % 2)
    candidates = []
    for e in range(y-radius, y+radius+1, 4):
        v = R(1,n)-E(n)*e-D(n)*x
        change = (pow(D(n), -1, 32)*v+16) % 32 - 16
        b = (v-D(n)*change)//32
        # The cutoff avoids non-periodic feasibility decisions beyond the initial strip.
        if n < 48 and min(b, x+change, e) < 0:
            continue
        score = abs(x+change-X(n))*U(n) + abs(e-y)*T(n)
        candidates.append((score, x+change, e, b))
    return min(candidates)[1:]


def Btarget(n, s):
    if s == 0:
        return B1(n)
    return ordinary(n,s)-A(n-8)-Y(n), Y(n), A(n-8)


@cache
def C1(n):
    """A square two-cut auxiliary problem. Order is full, carrier, A, B, B-carrier."""
    x, e = int(delta(X,n)), delta(Y,n)
    t = 6 if n % 2 else 2
    x += (pow(D(n), -1, 8)*(-E(n)*e-D(n)*x)+t) % 8 - t
    b, c, _ = B1(n-8)
    y = R(2,n)-D(n)*x-E(n)*e-32*b-24*c
    assert y % 8 == 0
    j = (y//8) % 4
    if n < 48 and j > c:
        j -= 4
    assert (y+24*j) % 32 == 0
    return x, e, (y+24*j)//32, b, c-j


def Ctarget(n, s):
    if s == 2:
        return C1(n)
    x, e, a = Btarget(n,s)
    v, w, z = B1(n-8)
    return x-v, e-w, a-z, v, w


def Dtarget(n, s):
    x, e, a, b, c = Ctarget(n,s)
    v, w, z, y, t = C1(n-8)
    return x-v, e-w, a-z, b-y, c-t, v, w


def weight(v):
    a,b,c,d,e = v
    return 4*(a+b+d)+3*(c+e)


def deficit(n, q, u, tags):
    return R(3,n)-D(n)*q-E(n)*u-8*weight(tags)


def normalize(n, s):
    """Strengthen by adding tags on the lower side or removing them on the upper side."""
    q,u,a,b,c,d,e = Dtarget(n,s)
    assert min(q,u,a,b,c,d,e) >= 0
    gap = deficit(n,q,u,(a,b,c,d,e))
    if s in (-1,1):
        assert gap == M(n)-ordinary(n,s)*D(n)
        assert s*gap <= 0
        # Reduce the absolute slack by a nonnegative combination of 32 and 24.
        h = abs(gap)//8
        extra_c = (-h) % 4 if h >= 6 else 0
        extra_a = (h-3*extra_c)//4
        assert extra_a >= 0
        a -= extra_a*s
        c -= extra_c*s
    else:
        assert gap == 0
    tags = (a,b,c,d,e)
    new_gap = deficit(n,q,u,tags)
    assert min(tags) >= 0 and min(0,gap) <= new_gap <= max(0,gap)
    return q, u, new_gap, tags


@cache
def base(r, q, u, gap):
    """Choose a dimension 24 or 25 seed with the same slack."""
    n = 24+r
    W = R(3,n)-D(n)*q-E(n)*u-gap
    assert W % 8 == 0 and W >= 0
    W //= 8
    z = 64-q-3*u//4
    J = 4*z+8*T(n)+6*U(n)
    e = min((W-4)//3, round(F(W*2*U(n), J)))
    e -= (e+W) % 4
    if e < 0:
        e += 4
    if (r,q,u,gap) == (1,12,36,0):
        e -= 8
    o = (W-3*e)//4
    a = round(F(o*z, z+2*T(n)))
    if r == 1:
        # The two-A row slice needs enough B and C full-normal columns.
        # This balancing heuristic only chooses the tests. The actual
        # coverage of every row follows from the certified matrix rank.
        target = round(F(1930-78*q-21*u,64))
        need = max(0,2*target-(o-a))
        move = min(a//2,need)
        change = (need-move+2)//3
        a -= move
        o += 3*change
        e -= 4*change
    tags = a, (o-a)//2, e//2, (o-a+1)//2, (e+1)//2
    assert min(tags) >= 0 and weight(tags) == W
    return tags


def minus(x, y):
    return tuple(a-b for a,b in zip(x,y))


def divide(tags, k, first=False):
    """Proportionally distribute tag counts among k equal-weight blocks."""
    a,b,c,d,e = tags
    W = weight(tags)//k
    assert k*W == weight(tags)
    z = (c+e)//k
    z -= (z+W) % 4
    l = (c+e-z*k)//4
    for i in range(k):
        ej = z+4*(i<l)
        oj = (W-3*ej)//4
        assert 0 <= oj <= a+b+d and 0 <= ej <= c+e
        cj = round(F(ej*c,c+e)) if c+e else 0
        aj = round(F(oj*a,a+b+d)) if a+b+d else 0
        bj = round(F((oj-aj)*b,b+d)) if b+d else 0
        row = aj, bj, cj, oj-aj-bj, ej-cj
        yield row
        if first:
            return
        a,b,c,d,e = minus((a,b,c,d,e),row)
    assert a == b == c == d == e == 0


def partition(tags, k):
    """Try width two first. Merge pairs into width four where necessary."""
    assert min(tags) >= 0 and k > 0
    a,b,c,d,e = tags
    W = weight(tags)//k
    assert W*k == weight(tags)
    lo = (-W) % 4
    hi = W//3
    hi -= (hi+W) % 4
    if lo*k <= c+e <= hi*k:
        yield from divide(tags,k)
    elif k % 2 == 0:
        yield from partition(tags,k//2)
    else:
        assert k > 1
        first = next(divide(tags,k,True))
        yield first
        yield from partition(minus(tags, first),k-1)


@cache
def packets(q,u,tags,halfwidth):
    """The assertions are sufficient for the induction regardless of how partition chooses."""
    assert u % 4 == 0
    W = 128-q-3*u//4
    assert W > 0
    rows = set()
    remaining = tags
    length = 0
    for v in partition(tags,halfwidth):
        w = 2*(weight(v)//W)
        assert w in (2,4) and min(v) >= 0
        assert 8*weight(v)+w*(4*q+3*u) == 512*w
        remaining = minus(remaining,v)
        length += w
        rows.add((w,q,u,v))
    assert length == 2*halfwidth and remaining == (0,0,0,0,0)
    return rows


def full_counts(q,u,tags):
    a,b,c,d,e = tags
    return ((q,0,u),(a,0,0),(b,0,c),(d,0,e))


def job(n,h,counts):
    assert len(counts)==h+1
    flat = tuple(z for triple in counts for z in triple)
    assert len(flat)==3*(h+1) and min(flat)>=0
    widths = [8]*min(3,h)+([n-24] if h==4 else [])
    rows = 512*(n-24) if h==4 else R(h,n)
    x,y,z = counts[0]
    cols = x*D(n)+y*(n-3)+z*E(n)
    for width,(x,y,z) in zip(widths,counts[1:]):
        cols += width*(4*x+y+3*z)
    order = min(rows,cols)
    filename = "mx-"+"-".join(map(str,(n,h,*flat)))+".txt"
    return (str(ROOT / filename), n, h, flat, order)


def fixed():
    # Exact mixed interpolation. The top uses the r=0 representative.
    for h in range(5):
        for m in ([0] if h==4 else range(8)):
            if h<2 or (h==2 and m==0):
                m += 8
            n = m+8*h
            counts = [(delta(A,n,h),delta(C,n,h),0)]
            if h:
                counts += [(delta(A,n-8,h-1),delta(C,n-8,h-1),0)]*h
            witness = job(n,h,counts)
            assert witness[-1]==R(h,n)
            yield witness
    for n in range(16,24):
        for s in (-1,0,1):
            x,e,a = Btarget(n,s)
            yield job(n,1,[(x,0,e),(a,0,0)])
    for n in range(24,32):
        for s in (-1,0,1,2):
            x,e,a,b,c = Ctarget(n,s)
            yield job(n,2,[(x,0,e),(a,0,0),(b,0,c)])


def check_tables():
    for n in range(8,48):
        assert M(n)==A(n)*D(n)+C(n)*(n-3)
        assert (2048*P(n)).denominator == 1 and integer(2048*P(n)) % 2
    for n in range(24,32):
        assert delta(A,n,3)==32 and delta(C,n,3)==0
        assert (64*delta(X,n)).denominator==1
        assert delta(X,n+8,2)==T(n)
        assert delta(Y,n+8,2)==U(n)
    for n in range(16,32):
        assert ordinary(n,-1)*D(n)<=M(n)<=ordinary(n,1)*D(n)
        assert ordinary(n,1) <= ordinary(n,-1)+1
    for n in range(16,64+PERIOD):
        x,e,a = B1(n)
        assert min(x,e,a)>=0 and x*D(n)+e*E(n)+32*a==R(1,n)
        if n>=24:
            x,e,a,b,c = C1(n)
            assert min(x,e,a,b,c)>=0 and x*D(n)+e*E(n)+32*(a+b)+24*c==R(2,n)
    # The degree bounds behind periodic continuation are proved in the notes.


def residual():
    check_tables()
    bases, top = set(), set()
    for n in range(32,64+PERIOD):
        for s in (-1,0,1,2):
            q,u,gap,tags = normalize(n,s)
            assert u%4==0
            a = 64-q-3*u//4
            assert a >= 1
            step = (a,T(n),U(n),T(n),U(n))
            top.update(packets(q,u,step,4))
            if n >= 64:
                # Independent arithmetic check of the period increment, including sign.
                old = Dtarget(n,s)
                new = Dtarget(n+PERIOD,s)
                assert old[:2]==new[:2]
                changes = minus(new[2:],old[2:])
                assert changes[1:] == tuple(STEPS*v for v in step[1:])
                err = changes[0]-STEPS*a
                if s in (-1,1):
                    assert 0 <= s*err <= STEPS
                else:
                    assert err==0
            # Peel whole eight-coordinate steps down to at most 167 coordinates.
            t = max(0,(n-32)//8-16)
            short = minus(tags,tuple(t*z for z in step))
            seed = base(n%2,q,u,gap)
            bases.add((n%2,q,u,gap))
            extra = minus(short,seed)
            top.update(packets(q,u,extra,(n-8*t-24)//2))
    for r,q,u,gap in sorted(bases):
        yield job(24+r,3,full_counts(q,u,base(r,q,u,gap)))
    for w,q,u,v in sorted(top):
        yield job(24+w,4,(*full_counts(0,0,v),(q,0,u)))


def inventory():
    return sorted(set(fixed()) | set(residual()))


def check_line(line, witness):
    file,n,h,flat,order = witness
    fields = line.split()
    assert fields[:2] == ["OK",file]
    metadata = dict(x.split("=",1) for x in fields[2:])
    assert metadata["p"]=="4" and int(metadata["n"])==n
    widths = [8]*min(3,h)+([n-24] if h==4 else [])+[0]*(4-h)
    assert list(map(int,metadata["h"].split(",")))==widths
    assert tuple(map(int,metadata["groups"].split(",")))==flat+(0,)*(3*(4-h))
    assert int(metadata["order"])==order and 0<int(metadata["det"])<251


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--jobs",action="store_true")
    modes.add_argument("--discover",type=Path)
    modes.add_argument("--verify",type=Path)
    modes.add_argument("--log",type=Path)
    parser.add_argument("--resume",action="store_true")
    args = parser.parse_args()
    tests = inventory()
    if args.discover:
        ROOT.mkdir(parents=True,exist_ok=True)
    if args.log:
        lines = args.log.read_text().splitlines()
        assert len(lines)==len(tests)
    for idx,witness in enumerate(tests):
        file,n,h,flat,order = witness
        if args.jobs:
            print(file, order)
        elif args.log:
            check_line(lines[idx],witness)
        elif args.discover:
            if args.resume and Path(file).exists():
                continue
            for seed in range(42,50):
                result = run([str(args.discover),file,str(n),str(h),str(seed),*map(str,flat)])
                if result.returncode == 0:
                    break
                if result.returncode != 1:
                    result.check_returncode()
            else:
                raise RuntimeError(file)
        elif args.verify:
            result = run([str(args.verify),file],capture_output=True,text=True,check=True)
            check_line(result.stdout,witness)
            print(result.stdout,end="",flush=True)
    if args.log or not (args.jobs or args.discover or args.verify):
        print(len(tests), "tests,", max(t[-1] for t in tests), "largest order")
        print("Tests by number of cuts",sorted(Counter(t[2] for t in tests).items()))


if __name__=="__main__":
    main()

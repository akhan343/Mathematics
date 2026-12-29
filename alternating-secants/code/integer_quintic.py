#!/usr/bin/env python3
"""Second reconstruction of both degree-five inventories, from transcript data.

Run with Python 3.9+ from the root. Use --trace and --signed to supply logs
from fresh determinant checks. No discovery or schedule module is imported.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

L, H = 15625, 78125
TYPES = (-1, 1, 0, 2, 3)
FULL = [(6,38,82,75,25), (14,55,97,80,25), (22,69,110,85,25),
        (27,85,126,90,25), (42,111,145,95,25)]
PART = [(16,53,68,30), (4,38,64,30), (0,49,75,30), (20,64,76,30), (7,44,67,30)]


def multiple(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def newton(coeff, t):
    # binomial(t, i) is interpreted polynomially for negative t too.
    y = 0
    v = 1
    for i, c in enumerate(coeff):
        y += c*v
        v = multiple(v*(t-i), i+1)
    return y


def diff(f, n, j):
    return f(n) if j == 0 else diff(f, n, j-1)-diff(f, n-5, j-1)


@lru_cache(256)
def A(n):
    return newton(FULL[n % 5], n//5-2)


@lru_cache(256)
def F(n):
    return newton(PART[n % 5], n//5-2)


def d(n):
    return 5*n-24


def g(n):
    return 4*n-15


def M(n):
    return n*(n-1)*(n-2)*(n-3)*(n-4)//120


@lru_cache(256)
def rows(n, h):
    if h == 5:
        return 625*(n-20)
    return diff(M, n, h)


def P(n):
    return multiple(L*M(n)-9576, d(n))


def X(n):
    return P(n)-L*(A(n-5)+F(n-5))


def Y(n):
    return F(n-5)


def near(x):
    return (x + L//2)//L


def endpoints(n):
    if n < 1920:
        return M(n)//d(n), (M(n)+d(n)-1)//d(n)
    lo = P(n)//L
    return lo, lo+1


def slack(n, s):
    return 0 if s >= 0 and s != 1 else M(n)-d(n)*endpoints(n)[s == 1]


def check(n, h, c, z):
    assert min(c) >= 0 and len(c) == 2*h+1
    nominal = d(n)*c[0]+g(n)*c[1]+25*(c[2]+sum(c[3::2]))+20*sum(c[4::2])
    assert rows(n,h)-nominal == z


@lru_cache(256)
def first(n, s):
    if s:
        v = (endpoints(n)[s == 1]-A(n-5)-Y(n), Y(n), A(n-5))
    elif n == 42:
        v = (841,1290,2439)
    else:
        choices = []
        mid = near(X(n))
        for k in range(-10, 11, 5):
            y = Y(n)+k
            rem = rows(n,1)-g(n)*y
            for x in range(mid-12, mid+13):
                a, r = divmod(rem-d(n)*x,25)
                if r or (n < 100 and min(x,y,a) < 0):
                    continue
                delta = L*x-X(n)
                choices.append((5*abs(delta)+abs(5*delta+4*k*L), abs(k), (x,y,a)))
        v = min(choices)[-1]
    check(n,1,v,slack(n,s))
    return v


@lru_cache(256)
def free(n, h):
    y = diff(Y,n,h)
    adjust = 0 if h == 1 else (11 if n % 5 == 4 else 12)
    x0 = near(diff(X,n,h))-adjust
    x = x0+((2-x0-g(n)*y) % 5)-2
    if h == 1 and n >= 25:
        b,c,_ = first(n,0)
        w,z = free(n,2)
        intervals = []
        for s in (-1,0,1):
            B,C,_ = first(n+5,s)
            v,u = B-b-w,C-c-y-z
            intervals.append((v-49+multiple(4*u,5),v))
        lo,hi = max(t[0] for t in intervals),min(t[1] for t in intervals)
        x = min((j for j in range(lo,hi+1) if (j-x) % 5 == 0),key=lambda j:abs(j-x))
        if n in (37,42):
            x += 5
    return x,y


@lru_cache(256)
def auxiliary(n,h):
    if h == 1:
        return first(n,0)
    x,y = free(n,h-1)
    w = multiple(rows(n,h)-d(n)*x-g(n)*y,5)
    if h == 3 and n < 20:
        e = (-w) % 5
        f = multiple(w-4*e,5)
        v = (x,y,f//3,(f+1)//3,0,(f+2)//3,e)
    else:
        b,c = (near(X(n-5)),max(0,Y(n-5))) if n < 20 else auxiliary(n-5,h-1)[:2]
        left = w-(h-1)*(5*b+4*c)
        choices = [j for j in range(-2,8) if (left-4*j) % 5 == 0 and c+j >= 0]
        j = min(choices)
        if h == 3:
            assert j <= 2
        v = (x,y,multiple(left-4*j,5),b,c+j)+(b,c)*(h-2)
    check(n,h,v,0)
    return v


def walk(n,s):
    if s in (-1,0,1):
        h,v = 1,first(n,s)
    else:
        h,v = s,auxiliary(n,s)
    # Transfer checks by recombining with the prescribed trace.
    while h < 4:
        t = auxiliary(n-5,h)
        new = tuple(i-j for i,j in zip(v,t))+t[:2]
        assert rows(n,h) == rows(n-5,h)+rows(n,h+1)
        h += 1
        check(n,h,new,slack(n,s))
        v = new
    return v


def transcript(path,trace):
    records = set()
    for line in path.read_text().splitlines():
        ok,name,*rest = line.split()
        assert ok == "OK" and Path(name).parent == Path("certificates/quintic")
        parts = dict(k.split("=") for k in rest)
        n,k,order,det = (int(parts[i]) for i in ("n","planes","order","det"))
        widths = tuple(map(int,parts["h"].split(",")))
        c = tuple(map(int,parts["groups"].split(",")))
        h = sum(v > 0 for v in widths)
        assert parts["p"] == "5" and 0 < det < 251 and sum(c) == k and len(c) == 18
        assert widths == tuple([5]*min(h,4)+([n-20] if h == 5 else [0]*(5-h)))
        assert not any(c[3*h+3:])
        with open(name) as file:
            assert list(map(int,file.readline().split())) == [-6,5,n,k,*widths,order,det]
        if trace:
            assert not any(c[2::3])
            v = tuple((c[3*j],c[3*j+1]) for j in range(h+1))
        else:
            assert not any(c[1::3]) and not c[5]
            v = tuple(c[i] for i in range(3*h+3) if i % 3 != 1 and i != 5)
        key = (n,h,v,order)
        assert key not in records
        records.add(key)
    return records


def trace_data():
    for n in range(10,40):
        assert A(n)*d(n)+F(n)*(n-4) == M(n)
        assert diff(X,n,3) == L and diff(Y,n,3) == 30
        assert diff(X,n,2) % 625 == diff(X,n,1) % 25 == 0
    for h,n0 in enumerate((10,15,15,15,20,25)):
        for n in range(n0,n0+(5 if h < 5 else 1)):
            v = [(diff(A,n,h),diff(F,n,h))]
            if h:
                v += [(diff(A,n-5,h-1),diff(F,n-5,h-1))]*h
            assert min(min(pair) for pair in v) >= 0
            yield n,h,tuple(v),rows(n,h)


def record(n,h,v,z):
    check(n,h,v,z)
    return n,h,v,rows(n,h)-max(z,0)


def refine(n,s,v):
    q,u,*tags = v
    old = slack(n,s)
    if old:
        left = abs(old)//5
        change = (-left) % 5 if left >= 12 else 0
        tags[2] -= s*change
        count = (left-4*change)//5
        k = min(tags[0],count) if s == 1 else count
        tags[0] -= s*k
        tags[max((1,3,5),key=lambda i:tags[i])] -= s*(count-k)
    after = (q,u,*tags)
    cost = [25,25,20,25,20,25,20]
    new = old + sum((x-y)*w for x,y,w in zip(v[2:],tags,cost))
    assert min(0,old) <= new <= max(0,old) and all(s*(x-y) >= 0 for x,y in zip(v[2:],tags))
    check(n,4,after,new)
    return new,tags


def distribute(total,weights):
    v = []
    for i,w in enumerate(weights):
        denom = sum(weights[i:])
        if not denom:
            z = 0
        else:
            q,r = divmod(total*w,denom)
            z = q+(2*r >= denom)
        v.append(z)
        total -= z
    assert not total
    return v


@lru_cache(None)
def packet(q,u,tags,width):
    """Reverse the proposed partition via repeated admissible weight tests."""
    assert width >= 2
    remaining = list(tags)
    columns = 625-5*q-4*u
    steps = []
    while width:
        w = 2+(width % 2)
        limit = multiple(columns*w,5)
        total = remaining[0]+sum(remaining[1::2])
        left = multiple(columns*2,5)
        least,most = left % 4, left//5-(left//5-left) % 4
        r = (width-w)//2
        options = [m for m in range(limit % 4,limit//5+1,4)
                   if r*least <= total-m <= r*most]
        f = min(options,key=lambda m:(abs(width*m-total*w),-m))
        b = multiple(limit-5*f,4)
        a,c,e,g0 = distribute(f,[remaining[0],*remaining[1::2]])
        d0,f0,h0 = distribute(b,remaining[2::2])
        piece = (a,c,d0,e,f0,g0,h0)
        assert min(piece) >= 0 and 25*(a+c+e+g0)+20*(d0+f0+h0)+w*(5*q+4*u) == 625*w
        steps.append((20+w,5,(0,0,*piece,q,u),625*w))
        width -= w
        remaining = [a-b for a,b in zip(remaining,piece)]
    assert not any(remaining)
    signed.update(steps)


def run():
    for n in range(15,1975+H):
        lo,hi = endpoints(n)
        assert lo >= 1 and lo <= hi <= lo+1 and lo*d(n) <= M(n) <= hi*d(n)
        if n < 20:
            for s in (-1,0,1):
                signed.add(record(n,1,first(n,s),slack(n,s)))
            for h in (2,3):
                signed.add(record(n,h,auxiliary(n,h),0))
            continue
        for s in TYPES:
            v = walk(n,s)
            if n < 25:
                signed.add(record(n,4,v,slack(n,s)))
                continue
            q,u = v[:2]
            a = 50-q-multiple(4*u,5)
            assert a >= 1
            step = (a,1,30,1,30,1,30)
            if n >= 1975:
                eps = L*endpoints(n)[s == 1]-P(n) if s in (-1,1) else 0
                assert eps == 0 or 0 <= s*eps <= L
                target = [q,u]+[x+L*y for x,y in zip(v[2:],step)]
                target[2] += eps
                assert tuple(target) == walk(n+H,s)
            z,tags = refine(n,s,v)
            W = multiple(5000-76*q-65*u-z,5)
            F0 = W//13
            f = next(i for i in range(F0-2,F0+2) if (W-5*i) % 4 == 0)
            b = multiple(W-5*f,4)
            seed = (0,(f+2)//3,b//3,(f+1)//3,(b+1)//3,f//3,(b+2)//3)
            signed.add(record(20,4,(q,u,*seed),z))
            copies = max(0,(n-20)//5-17)
            for x,y,w in zip(tags,seed,step):
                copies = min(copies,(x-y)//w)
            assert copies >= 0
            last = tuple(x-y-copies*w for x,y,w in zip(tags,seed,step))
            packet(q,u,step,5)
            packet(q,u,last,n-20-5*copies)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--trace",type=Path,default=Path("logs/verify-quintic.log"))
    p.add_argument("--signed",type=Path,default=Path("logs/verify-quintic-signed.log"))
    args = p.parse_args()
    trace = set(trace_data())
    assert len(trace) == 26 and trace == transcript(args.trace,True)
    print("Checked trace inventory", len(trace), flush=True)
    signed = set()
    run()
    print("Reconstructed signed inventory", len(signed), sorted(Counter(r[1] for r in signed).items()), flush=True)
    assert len(signed) == 7055 and signed == transcript(args.signed,False)
    print("Matched all transcript records and headers. Determinants require separate replay.")

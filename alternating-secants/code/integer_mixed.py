#!/usr/bin/env python3
"""Independent integer reconstruction of the finite calculation in mixed.tex.

Run at the project root. Use --log FILE to audit replay metadata and certificate
headers, or --verify EXE to also recompute each determinant with verify.cpp.
The schedule and partition checks use only Python's standard library.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("Assertions are part of the checks. Run without -O.")

PERIOD = 16384
SCALE = 2048
TABLE = (1197, 969, 261, 225, 477, 633, 309, 657)


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def nearest(a, b):
    """Round a/b to the nearest integer, breaking ties toward even."""
    q, r = divmod(a, b)
    return q + (2*r > b or (2*r == b and q % 2 == 1))


def M(n):
    return comb(n, 4)


def d(n):
    return 4*n - 15


def g(n):
    return 3*n - 4


def diff(f, n, h):
    return sum((-1)**i * comb(h, i) * f(n-8*i) for i in range(h+1))


@cache
def rows(n, h):
    return diff(M, n, h) if h < 4 else (n-24)*512


@cache
def scaled_P(n):
    return exact(SCALE*M(n) - 1155, d(n))


def scaled_z(n):
    """Return 512 z(n)."""
    return 32*(3+24*(n % 2))*(n//8-1) + TABLE[n % 8]


@cache
def full(n):
    return exact(3*scaled_P(n) - 4*(n-3)*scaled_z(n) - 3*385, 3*SCALE)


@cache
def partial(n):
    return exact(scaled_P(n)-scaled_z(n), 512) - 4*full(n)


def scaled_X(n):
    return scaled_P(n) - SCALE*(full(n-8)+partial(n-8))


def Y(n):
    return partial(n-8)


def slopes(n):
    return (5, 36) if n % 2 else (29, 4)


def endpoints(n):
    if n < 32:
        return M(n)//d(n), -(-M(n)//d(n))
    return scaled_P(n)//SCALE, scaled_P(n)//SCALE+1


def slack(n, s):
    return 0 if s in (0, 2) else M(n)-d(n)*endpoints(n)[s > 0]


@cache
def B(n, s):
    """One-block systems. Enumerate the entire 32-position search window."""
    if s:
        return endpoints(n)[s > 0]-full(n-8)-Y(n), Y(n), full(n-8)
    if n in (16, 17, 27):
        return {16: (26, 5, 8), 17: (30, 8, 9), 27: (90, 56, 31)}[n]
    X = scaled_X(n)
    center = nearest(X, SCALE)
    T, U = slopes(n)
    candidates = []
    for e in ([Y(n)] if n % 2 == 0 else range(Y(n)-16, Y(n)+17, 4)):
        target = rows(n, 1)-g(n)*e
        for x in range(center-16, center+16):
            tag, residue = divmod(target-d(n)*x, 32)
            if residue or (n < 48 and min(x, e, tag) < 0):
                continue
            score = U*abs(SCALE*x-X) + T*SCALE*abs(e-Y(n))
            candidates.append((score, x, e, tag))
    return min(candidates)[1:]


@cache
def C(n, s):
    """Two-block systems. Enumerate the congruence defining the square case."""
    b, t, r = B(n-8, 0)
    if s != 2:
        x, e, a = B(n, s)
        return x-b, e-t, a-r, b, t
    first = diff(scaled_X, n, 1)//SCALE - (6 if n % 2 else 2)
    e = diff(Y, n, 1)
    x, = [x for x in range(first, first+8) if (x*d(n)+e*g(n)) % 8 == 0]
    y = rows(n, 2)-x*d(n)-e*g(n)-32*b-24*t
    j = exact(y, 8) % 4
    if n < 48 and j > t:
        j -= 4
    return x, e, exact(y+24*j, 32), b, t-j


def three(n, s):
    x, e, a, b, c = C(n, s)
    v, w, z, y, t = C(n-8, 2)
    return x-v, e-w, a-z, b-y, c-t, v, w


def weight(tags):
    a, b, c, e, f = tags
    return 4*(a+b+e) + 3*(c+f)


def groups(q, u, tags):
    a, b, c, e, f = tags
    return (q, 0, u, a, 0, 0, b, 0, c, e, 0, f)


def sizes(n, h, flat):
    assert len(flat) == 3*(h+1) and min(flat) >= 0
    cols = flat[0]*d(n) + flat[1]*(n-3) + flat[2]*g(n)
    for t in range(1, h+1):
        x, y, z = flat[3*t:3*t+3]
        cols += (4*x+y+3*z)*(8 if t < 4 else n-24)
    return rows(n, h), cols


def replay(executable):
    paths = sorted(Path("certificates/mixed").glob("mx-*.txt"))
    for i in range(0, len(paths), 100):
        result = subprocess.run([executable, *paths[i:i+100]], check=True,
                                text=True, stdout=subprocess.PIPE)
        yield from result.stdout.splitlines()


def read_records(lines):
    """Read the seed proposals directly from the records, keyed by their slack."""
    records, seeds = set(), {}
    for line in lines:
        ok, name, *rest = line.split()
        meta = dict(w.split("=", 1) for w in rest)
        assert ok == "OK" and len(meta) == len(rest)
        assert meta["p"] == "4" and 1 <= int(meta["det"]) <= 250
        n = int(meta["n"])
        widths = tuple(map(int, meta["h"].split(",")))
        h = sum(w > 0 for w in widths)
        assert widths == tuple([8]*min(h, 3) + ([n-24] if h == 4 else [0]*(4-h)))
        raw = tuple(map(int, meta["groups"].split(",")))
        assert len(raw) == 15 and sum(raw) == int(meta["planes"])
        assert not any(raw[3*(h+1):])
        flat = raw[:3*(h+1)]
        rank = int(meta["order"])
        r, k = sizes(n, h, flat)
        assert (r, k, min(r, k)) == (int(meta["rows"]), int(meta["bound"]), rank)
        with Path(name).open() as fh:
            header = list(map(int, fh.readline().split()))
        assert header == [-5, 4, n, sum(raw), *widths, rank, int(meta["det"])]
        key = (n, h, flat)
        assert key not in records
        records.add(key)
        if h == 3 and n in (24, 25) and not any(flat[1::3]):
            q, u = flat[0], flat[2]
            tags = tuple(flat[i] for i in (3, 6, 8, 9, 11))
            assert flat == groups(q, u, tags)
            seed_key = (n, q, u, r-k)
            assert seed_key not in seeds
            seeds[seed_key] = tags
    return records, seeds


def propose(tags, count):
    """Integer realization of the paper's packet heuristic.

    Allocate carrier totals congruent to minus the packet weight modulo four.
    If those totals do not fit at width two, reserve one packet for odd
    multiplicity and group the rest into pairs. No success is inferred here.
    """
    a, b, c, e, f = tags
    quota = exact(weight(tags), count)
    least = (-quota) % 4
    greatest = quota//3 - (quota//3 + quota) % 4
    if not least*count <= c+f <= greatest*count and count % 2 == 0:
        yield from propose(tags, count//2)
        return
    small = (c+f)//count
    small -= (small+quota) % 4
    large_count = exact(c+f-count*small, 4)
    for i in range(count):
        carriers = small + 4*(i < large_count)
        ordinary = exact(quota-3*carriers, 4)
        ai = nearest(ordinary*a, a+b+e) if a+b+e else 0
        bi = nearest((ordinary-ai)*b, b+e) if b+e else 0
        ci = nearest(carriers*c, c+f) if c+f else 0
        ei, fi = ordinary-ai-bi, carriers-ci
        yield ai, bi, ci, ei, fi
        a, b, c, e, f = a-ai, b-bi, c-ci, e-ei, f-fi
        # Only the first packet is taken at this width in the odd case.
        if i == 0 and not least*count <= tags[2]+tags[4] <= greatest*count:
            assert count > 1
            yield from propose((a, b, c, e, f), count-1)
            return


def audit(records, seeds):
    required = set()

    def demand(n, h, flat, gap):
        r, k = sizes(n, h, flat)
        assert r-k == gap
        key = (n, h, flat)
        assert key in records, key
        required.add(key)

    @cache
    def packets(q, u, tags, width):
        assert width > 0 and width % 2 == 0 and min(tags) >= 0
        rest = list(tags)
        remaining = width
        for v in propose(tags, width//2):
            w = exact(8*weight(v), 512-4*q-3*u)
            assert w in (2, 4) and min(v) >= 0
            remaining -= w
            for j in range(5):
                rest[j] -= v[j]
            demand(24+w, 4, groups(0, 0, v)+(q, 0, u), 0)
        assert remaining == 0 and rest == [0]*5

    for h, lo in enumerate((8, 16, 17, 24, 32)):
        for n in range(lo, lo+(8 if h < 4 else 1)):
            f = (diff(full, n, h), diff(partial, n, h), 0)
            if h:
                f += (diff(full, n-8, h-1), diff(partial, n-8, h-1), 0)*h
            demand(n, h, f, 0)
    for n in range(16, 24):
        for s in (-1, 0, 1):
            x, e, a = B(n, s)
            demand(n, 1, (x, 0, e, a, 0, 0), slack(n, s))
    for n in range(24, 32):
        for s in (-1, 0, 1, 2):
            x, e, a, b, t = C(n, s)
            demand(n, 2, (x, 0, e, a, 0, 0, b, 0, t), slack(n, s))

    for n in range(8, 64+PERIOD):
        assert scaled_P(n) % 2 == 1
        assert full(n)*d(n)+partial(n)*(n-3) == M(n)
        if n < 16:
            continue
        low, high = endpoints(n)
        assert low*d(n) <= M(n) <= high*d(n) and low <= high <= low+1
        if n < 32:
            continue
        T, U = slopes(n)
        assert diff(scaled_X, n, 2) == SCALE*T and diff(Y, n, 2) == U
        for s in (-1, 0, 1, 2):
            q, u, *v = three(n, s)
            assert min(v+[q, u]) >= 0 and u % 4 == 0
            step = (64-q-3*u//4, T, U, T, U)
            assert step[0] >= 1
            residual = rows(n, 3)-d(n)*q-g(n)*u
            gap = residual-8*weight(v)
            assert gap == slack(n, s)
            if n >= 64:
                eps = 0 if s in (0, 2) else endpoints(n)[s > 0]*SCALE-scaled_P(n)
                assert 0 <= s*eps <= SCALE
                jumps = tuple(SCALE*z for z in step)
                target = tuple(v[i]+jumps[i]+eps*(i == 0) for i in range(5))
                assert three(n+PERIOD, s) == (q, u, *target)
            packets(q, u, step, 8)

            # Strengthen the test, then subtract one seed and whole steps.
            h = abs(gap)//8
            j = (-h) % 4 if h >= 6 else 0
            da = (h-3*j)//4
            assert min(da, j) >= 0
            v[2] -= j*s
            v[0] -= da*s
            new_gap = residual-8*weight(v)
            assert min(0, gap) <= new_gap <= max(0, gap) and min(v) >= 0
            start = 24+n % 2
            seed = seeds[start, q, u, new_gap]
            demand(start, 3, groups(q, u, seed), new_gap)
            t = max(0, (n-32)//8-16)
            extra = tuple(x-y-t*z for x, y, z in zip(v, seed, step))
            packets(q, u, extra, n-start-8*t)
    assert records == required
    print("Checked", 4*(32+PERIOD), "three-block transfers and", PERIOD, "period increments per type")
    print(len(required), "exact matches by block count", sorted(Counter(k[1] for k in required).items()))


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--log", type=Path, help="audit replay transcript and certificate headers")
    mode.add_argument("--verify", type=Path, help="rerun an executable compiled from verify.cpp")
    args = parser.parse_args()
    if args.log:
        audit(*read_records(args.log.read_text().splitlines()))
        print("Transcript audit only. Determinants were not recomputed.")
    else:
        audit(*read_records(replay(args.verify.resolve())))
        print("Determinants replayed by", args.verify)


if __name__ == "__main__":
    main()

"""Slow reference replay. Python integers only, no inputs from the search code."""
import argparse
from csv import reader
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
D, U, S = 1 << 50, 1 << 53, 1 << 30


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def orbits(d):
    # Intersect unit tests. Remove all factors of two by repeated division.
    tests = []
    n = d
    for p in range(3, d+1, 2):
        if n % p:
            continue
        g = p-1
        while g % 2 == 0:
            g //= 2
        mod = 1
        while n % p == 0:
            n //= p
            mod *= p
        tests.append((mod, g))
    H = {u for u in range(d) if gcd(u, d) == 1 and
         all(pow(u, g, mod) == 1 for mod, g in tests)}
    free = set(range(1, d))
    pairs = []
    while free:
        s = min(free)
        block = {s*u % d for u in H}
        opposite = {d-j for j in block}
        require(s in block and not (block & opposite) and block | opposite <= free, 'orbits')
        free -= block | opposite
        pairs.append((s, block, opposite))
    return pairs


def decode(code, index):
    p, neg = divmod(code, 2)
    require(abs(p) <= D, 'coordinate')
    def part(x):
        return (-1 if (x < 0) ^ bool(neg) else 1)*(abs(x)*U//(D*D+p*p))
    return part(D*D-p*p), part(2*D*p), index, 1


def nearest(a, b):
    require(b > 0, 'divisor')
    return (-1 if a < 0 else 1)*((2*abs(a)+b)//(2*b))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def verify(d, k, codes):
    require(4097 <= d <= 8191 and d % 2, 'dimension')
    pairs = orbits(d)
    m = 3*len(pairs)
    require(len(codes) == m and k == 2*len(pairs), 'shape')
    anchor = [decode(z, j) for j, z in enumerate(codes)]
    a = [(0, 0, 0, 0)]*d
    b = [(U, 0, 0, 0)]*d
    for i, (_, plus, minus) in enumerate(pairs):
        x, y, _, _ = anchor[i]
        for j in plus:
            a[j] = anchor[i]
            b[j] = anchor[len(pairs)+2*i]
        for j in minus:
            a[j] = (x, -y, i, -1)
            b[j] = anchor[len(pairs)+2*i+1]
    peak, C = 0, []
    for s, _, _ in pairs:
        re, im, dx, dy = 0, 0, [0]*m, [0]*m
        for v in (a, b):
            for (x, y, i, h), (z, w, j, g) in zip(v, v[s:]+v[:s], strict=True):
                r, t = x*z + y*w, y*z - x*w
                re += r
                im += t
                # Both factors are differentiated, including repeated coordinates.
                dx[i] -= 2*h*t
                dy[i] += 2*h*r
                dx[j] += 2*g*t
                dy[j] -= 2*g*r
        peak = max(peak, abs(re), abs(im))
        for row in (dx, dy):
            C.append([nearest(c*S, U*U) for c in row])
    up = (peak+U-1)//U + 8*d
    r = next(i for i in range(-4, 11) if 1024*d*k*up <= 2**(53+2*i))
    T = 2**(60+2*r)
    require(4096*k*m <= T and 64*d*S <= U, 'grid')
    G = [[dot(u,v) - (5*T//16 if i == j else 0)
          for j, v in enumerate(C)] for i, u in enumerate(C)]
    L = []
    for i, row in enumerate(G):
        w = []
        for j, v in enumerate(L):
            w.append(nearest(row[j]-dot(w,v),v[-1]))
        diag = row[i]-dot(w,w)
        require(diag > 0, 'positive diagonal')
        L.append(w+[isqrt(diag)])
    err = max(sum(abs(z-dot(u, v)) for z, v in zip(row, L)) for row, u in zip(G, L))
    require(32*err <= T, 'error')
    return [k, up, r, err]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dims', nargs='*', type=int)
    parser.add_argument('--max-k', type=int, default=32)
    args = parser.parse_args()
    with (ROOT/'bounds.csv').open() as f:
        expected = {int(row[0]):list(map(int,row[1:])) for row in reader(f)}
    ds = args.dims or [d for d, row in expected.items() if row[0] <= args.max_k]
    require(len(ds) > 0, 'empty selection')
    for d in ds:
        n,k,*codes = map(int, (ROOT/'candidates'/f'{d}.txt').read_text().split())
        require(n == d and verify(d,k,codes) == expected[d], f'd={d}')
        print(d,k,flush=True)
    print(f'Passed {len(ds)} independent arbitrary-precision checks')


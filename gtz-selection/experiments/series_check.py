"""Independent exact certificate replay. The operation words are ignored.
All vector coordinates are relative to the row scale sqrt(scales[i]).
"""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("invalid series or exchange certificate")


def det(a):
    if not a:
        return 1
    return sum((-1)**j * u * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, u in enumerate(a[0]) if u)


def form(b, d):
    return [[sum(x * y * v for x, y, v in zip(c, e, d)) for e in zip(*b)] for c in zip(*b)]


def rank(a):
    h = {}
    for r in a:
        for k in h:
            if r[k]:
                r = [x-r[k]*y for x,y in zip(r, h[k])]
        if any(r):
            i = next(i for i, x in enumerate(r) if x)
            h[i] = [F(x, r[i]) for x in r]
    return len(h)


def series(data):
    b = [list(map(F, r)) for r in data['vectors']]
    w = list(map(F, data['weights']))
    l = list(map(F, data['scales']))
    n, r = len(b), len(b[0])
    require(len(w) == n == len(l) and 0 < r < n and all(len(a) == r for a in b))
    require(sum(w) == 1 and min(w+l) > 0 and rank(b) == r)
    out = [F(0)] * (n*n)
    vectors = []
    keys = set()
    bases = set()
    for t in combinations(range(n), r):
        if not det([b[i] for i in t]):
            continue
        key = ','.join(map(str, t))
        keys.add(key)
        bases.add(frozenset(t))
        a = F(data['multipliers'][key])
        require(a > 0)
        d = [int(i in t)-w[i] for i in range(n)]
        m = form(b, [p*q for p,q in zip(d,l)])
        # Explicitly solve for a nonzero kernel vector by cofactors.
        y = next(v for j in range(r)
                 if any(v := [(-1)**(j+k) * det([row[:k]+row[k+1:] for i,row in enumerate(m)
                                                    if i != j]) for k in range(r)]))
        require(all(sum(q*v for q,v in zip(row,y)) == 0 for row in m))
        # A transverse (r-1)-plane must have positive definite restriction.
        ix = [k for k in range(r) if k != next(i for i,v in enumerate(y) if v)]
        for j in range(1,r):
            require(det([[m[k][h] for h in ix[:j]] for k in ix[:j]]) > 0)
        raw = [sum(q*v for q,v in zip(row,y)) for row in b]
        require(all(raw))
        u = [F(v, raw[0]) for v in raw]
        z = [d[i]*u[i]*u[j] for i in range(n) for j in range(n)]
        vectors.append(z)
        out = [x+a*y for x,y in zip(out,z)]
    require(set(data['multipliers']) == keys and not any(out))
    dim = rank(vectors)
    require(dim == r*(n-r))
    count = sum(all(frozenset(t)-{j} in bases for j in t) for t in combinations(range(n), r+1))
    print(data['name'], (n,r), 'bases', len(keys), 'tensor rank', dim, 'complete sets', count)
    if data['name'] == 'three-paths':
        require(count == 0)


def exchange():
    b = [[6,0,0], [0,6,0], [0,0,6], [5,5,5], [5,5,5], [1,-5,-5]]
    wins = []
    one = []
    for t in combinations(range(6), 3):
        v = abs(det([b[i] for i in t]))
        require(v == 216 if t == (0,1,2) else v < 216)
        m = form(b, [6*int(i in t)-1 for i in range(6)])
        if t[1] < 3:
            require(det(m) < 0)
            one.append(det(m))
        if det(m) > 0:
            require(m[0][0] > 0 and det([x[:2] for x in m[:2]]) > 0)
            wins.append(t)
        else:
            require(det(m) < 0)
    require(len(one) == 10 and len(wins) == 4)
    print('Maximum-volume neighborhood determinants', one, 'successful triples', wins)


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[1] / 'certificates' / 'series' / 'examples.json'
    for case in json.loads(path.read_text()):
        series(case)
    exchange()


"""Check the degree-three and degree-four top Hilbert bounds in SYM_SYZ.md.

There is no degree-six or affine rank conclusion. All modular ranks use
python-flint. The trace-word identity is checked over the integers.
"""
from collections import Counter
from itertools import combinations_with_replacement as monomials, product
import sys
import time

import flint
from sym_rank import DATA, M, MASK, p, require, slice_basis


def flip(word):
    """Exchange the two ends of every rectangular factor. J stays J."""
    return word.swapcase().replace('J', 'j')


def canonical(word):
    """Trace, modulo J² = -I, cyclic permutation, and transpose."""
    sign = 1
    while 'jj' in word:
        word = word.replace('jj', '', 1)
        sign = -sign
    while word.startswith('j') and word.endswith('j'):
        word = word[1:-1]
        sign = -sign
    require(word, 'nonempty word')
    transposed = flip(word[::-1])
    entries = []
    for w in (word, transposed):
        entries.extend((w[i:]+w[:i], sign) for i in range(len(w)) if w[i] != 'j')
        sign *= (-1)**word.count('j')
    rep, coeff = min(entries)
    # A word equal to its own negative has trace zero in characteristic zero.
    return rep, 0 if (rep, -coeff) in entries else coeff


def trace_words():
    # x, d are the unknown and the datum. X, D are their transposes.
    # In this list the first five occurrences of Xjx are S. The last
    # two terms use 2E = Xx + jXxj.
    terms = [(1, 'XjxXdjDd'), (-1, 'XjxjDxDd'), (-1, 'XjxjDjxDjd'),
             (1, 'XjxDjxjDjd'), (-1, 'XjxDxDdj'),
             (1, 'XxjDjxDd'), (1, 'jXxjjDjxDd')]
    orbit = [(1, 'Dx'), (-1, 'Xd'), (-1, 'jDxj'), (1, 'jXdj')]
    factor = [(1, 'jXjxDd'), (-1, 'XjdjXd'), (1, 'XdjXjd'), (1, 'jXjdDx')]
    diff = terms + [(-a*b, u+v) for a, u in orbit for b, v in factor]
    result = Counter()
    for a, word in diff + [(-a, flip(w)) for a, w in diff]:
        rep, sign = canonical(word)
        result[rep] += a*sign
    require(all(v == 0 for v in result.values()), 'trace-word identity')


def generators(j):
    out = []
    for a, b in product(range(4), repeat=2):
        u = M(8, 8, p)
        for k, l in [(a, b), (a+4, b+4), (a, b+4), (b, a+4)]:
            u[k, l] += 1
            u[l, k] -= 1
        require(u.transpose() == -u and j*u == u*j, 'orbit generator')
        out.append(u)
    return out


def tr(a):
    return sum(a[i, i] for i in range(8))


def quadrics(x, j):
    y = x.transpose()
    g, h = y*x, x*y
    inv2 = pow(2, -1, p)
    q = (y*j*x, x*j*y, (g+j*g*j)*inv2, (h+j*h*j)*inv2)
    return sum([a.entries() for a in q], [])


def scalar(x, d, s, e, j):
    u = d.transpose()
    return tr(s*x.transpose()*d*j*u*d - s*j*u*x*u*d - s*j*u*j*x*u*j*d
              + s*u*j*x*j*u*j*d - s*u*x*u*d*j + 2*e*j*u*j*x*u*d)


def syzygies(x, j, d, orbit, s, t, e, f):
    # The tuple (s,t,e,f) here is a coefficient of the quadratic
    # system, not its value at x. The result is linear in that tuple.
    def left(y, u, k, a, b, c):
        return tr(u.transpose()*((k*c-c*k)*y - k*j*y*a + b*k*y*j))

    return ((x*j*s-t*j*x).entries() +
            (2*f*x-j*x*s-2*x*e+t*x*j).entries() +
            [left(x, d, k, s, t, f) for k in orbit] +
            [left(x.transpose(), d.transpose(), k, t, s, e) for k in orbit] +
            [scalar(x, d, s, e, j)-scalar(x.transpose(), d.transpose(), t, f, j)])


def linear():
    d, basis, tags = slice_basis(DATA['marked'], simple=True)
    j = M(8, 8, p)
    for i in range(8):
        j[i, i ^ 4] = 1 if i < 4 else -1
    orbit = generators(j)
    cols = list(monomials(range(32), 2))
    diag = [quadrics(x, j) for x in basis]
    coeff = [diag[a] if a == b else
             [c-u-v for c, u, v in zip(quadrics(basis[a]+basis[b], j), diag[a], diag[b])]
             for a, b in cols]
    echelon, n = M(coeff, p).transpose().rref()
    require(n == 95, 'quadratic rank')
    r = echelon.tolist()[:n]
    piv = [next(i for i, v in enumerate(row) if v) for row in r]
    qt = [tags[cols[i][0]] ^ tags[cols[i][1]] for i in piv]
    require(all(not v or (tags[a] ^ tags[b]) == g
                for g, row in zip(qt, r) for (a, b), v in zip(cols, row)), 'quadratic split')
    vectors = [tuple(M(8, 8, coeff[h][i:i+64], p) for i in range(0, 256, 64)) for h in piv]
    v = M([syzygies(x, j, d, orbit, *w) for x in basis for w in vectors], p)
    require(v.rank() == 161, 'independent linear syzygies')
    linear_basis = {}
    for g in sorted(set(tags)):
        domain = [(i, k) for i in range(32) for k in range(n) if tags[i] ^ qt[k] == g]
        u = M([[v[n*i+k, l] for l in range(161)] for i, k in domain], p)
        words = [(i, a, b) for i, a, b in monomials(range(32), 3)
                 if tags[i] ^ tags[a] ^ tags[b] == g]
        ids = {x: i for i, x in enumerate(words)}
        w = M(len(words), len(domain), p)
        for h, (i, k) in enumerate(domain):
            for y, a in zip(cols, r[k]):
                if a:
                    w[ids[tuple(sorted((*y, i)))], h] += a
        require((w*u).rank() == 0, 'linear identities')
        h, rank = u.transpose().rref()
        actual = w.rank()
        require(rank + actual == len(domain), 'cubic exactness')
        print('degree 3, grade', g, 'linear syzygies', rank, 'Hilbert', len(words)-actual)
        linear_basis[g] = [{x: int(a) for x, a in zip(domain, row) if a}
                           for row in h.tolist()[:rank]]
    return tags, cols, piv, qt, linear_basis, r


def quartic(tags, cols, piv, qt, linear_basis, r):
    # Divide the quartic presentation by the independent Koszul rows.
    g = MASK
    lead = {cols[u]: i for i, u in enumerate(piv)}
    free = [(k, x) for k in range(95) for x in cols
            if x not in lead and qt[k] ^ tags[x[0]] ^ tags[x[1]] == g]
    symmetric = [(a, b) for a, b in monomials(range(95), 2) if qt[a] ^ qt[b] == g]
    slot = {z: i for i, z in enumerate(free + symmetric)}
    require(len(slot) == 5601, 'domain modulo Koszul rows')
    multiples = [(i, v) for i in range(32) for v in linear_basis[tags[i] ^ g]]
    a = M(len(multiples), len(slot), p)
    for row, (i, syz) in enumerate(multiples):
        for (j, k), v in syz.items():
            x = tuple(sorted((i, j)))
            if x not in lead:
                a[row, slot[k, x]] += v
            else:
                l = lead[x]
                a[row, slot[min(k, l), max(k, l)]] += v
                for y, b in zip(cols, r[l]):
                    if b and y != x:
                        a[row, slot[k, y]] -= b*v
    lower = a.rank()
    require(a.nrows() == 603 and lower == 582, 'prolonged linear identities')
    # Check the complementary rank directly on all quartic multiples.
    words = [(i, j, k, l) for i, j, k, l in monomials(range(32), 4)
             if tags[i] ^ tags[j] ^ tags[k] ^ tags[l] == g]
    ids = {w: i for i, w in enumerate(words)}
    domain = [(k, x) for k in range(95) for x in cols if qt[k] ^ tags[x[0]] ^ tags[x[1]] == g]
    w = M(len(domain), len(words), p)
    for i, (k, x) in enumerate(domain):
        for y, b in zip(cols, r[k]):
            if b:
                w[i, ids[tuple(sorted(x+y))]] = b
    rank = w.rank()
    require((len(domain), len(words), rank) == (6132, 6440, 5019), 'quartic matrix')
    require(rank + lower == len(slot), 'quartic exactness')
    print('degree 4, grade', g, 'Koszul', len(domain)-len(slot), 'products', lower,
          'rank', rank, 'Hilbert', len(words)-rank)


if __name__ == '__main__':
    start = time.monotonic()
    print('Python', sys.version.split()[0], 'flint', flint.__version__, 'p', p)
    trace_words()
    quartic(*linear())
    print('seconds', round(time.monotonic()-start, 2))

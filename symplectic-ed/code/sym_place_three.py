"""J-stable rank-three stratum of the marked boundary over F_1009.

This computation is external to Lean. See SYM_PLACE.md for the argument.
The unprojected rank-three and rank-four strata remain open.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import platform
import random
import sys

import flint
import numpy as np
from sym_place_rank import (DATA, M, array, grades, matrix, minor_pencil, next_degrees,
                            p, profile, prolong, require, setup, slice_basis)


def linear_side(plus, pairs, quad):
    """When one projection vanishes, all quadratic values are proportional
    to a matrix of rank two. A nonzero vector would give rank one."""
    terms = [quad]
    for i in range(32):
        r = np.zeros((32, len(pairs)), dtype=np.int64)
        for j in range(32):
            r[:, pairs.index(tuple(sorted((i, j))))] = plus[j, :4].ravel()
        terms.append(r)
    ids, table = profile(np.concatenate(terms))
    require(len(ids) == 1, 'linear side')
    gram = matrix([[table[pairs.index(tuple(sorted((i, j)))), 0] for j in range(32)]
                   for i in range(32)])
    require(gram.rank() == 2, 'rank-one contradiction')
    print('zero projection, one quadratic slot, symmetric array rank two', flush=True)


def split():
    """Bound ranks of the J projections on the left by one and two.
    Keep only the isolated-pair sign since transpose and mirror move this chart."""
    basis, tags, pairs, quad = setup()
    color = [t & 2 for t in tags]
    plus, minus = np.zeros_like(basis), np.zeros_like(basis)
    plus[:, :4] = (basis[:, :4]+469*basis[:, 4:]) % p
    minus[:, :4] = (basis[:, :4]-469*basis[:, 4:]) % p
    linear_side(plus, pairs, quad)
    gram = np.array([((basis[i].T@basis[j]) if i == j else
                     basis[i].T@basis[j]+basis[j].T@basis[i]).ravel()
                     for i, j in pairs]).T % p
    ones = [(i,) for i in range(32)]
    q2 = minor_pencil(plus, pairs, ones, plus, 2)
    quad = np.concatenate([quad, gram, q2.reshape(len(pairs), -1).T])
    t, n = matrix(quad[np.any(quad, axis=1)]).rref()
    q = array(t)[:n]
    free, _ = profile(q)
    words2 = [pairs[i] for i in free]
    require(len(words2) == 257, 'split quadrics')
    cols3 = list(combinations_with_replacement(range(32), 3))[::-1]
    words3, normal = [], {}
    col3 = grades(cols3, color)
    minors = minor_pencil(minus, pairs, ones, minus, 2)
    nonzero = [i for i, r in enumerate(combinations(range(8), 3)) if r[-1] < 4]
    for c in [0, 2]:
        cols = [cols3[i] for i in np.flatnonzero(col3 == c)]
        rows = prolong(q, pairs, cols, color, c)
        extra = minor_pencil(minus, cols, pairs, minors, 3)[:, nonzero].reshape(len(cols), -1).T
        rows = np.concatenate([rows, extra[np.any(extra, axis=1)]])
        m = matrix(rows)
        del rows
        r, k = m.rref()
        a = array(r)[:k]
        piv = np.argmax(a != 0, axis=1)
        require(sorted(set(piv.tolist())) == piv.tolist(), 'pivot order')
        free = np.setdiff1d(np.arange(len(cols)), piv)
        out = np.zeros((len(cols), len(free)), dtype=np.int64)
        out[free] = np.eye(len(free), dtype=np.int64)
        out[piv] = -a[:, free] % p
        require(m*matrix(out) == M(m.nrows(), len(free), p), 'cubic relations')
        words3 += [cols[i] for i in free]
        normal.update(zip(cols, out))
        print('isolated sign', c, 'cubic columns', len(cols), 'free', len(free), flush=True)
        del m, r, a
    require(all(w[1:] in words2 for w in words3), 'suffix basis')
    require(len(words3) == 645, 'split cubics')
    return next_degrees(words2, words3, normal, color, expected=(501, 464, 464, 464))


def field_rank(a):
    """Eight-dimensional Gaussian elimination over a FLINT extension field."""
    a = a.copy()
    r = 0
    for j in range(8):
        for i in range(r, 8):
            if a[i, j] != 0:
                break
        else:
            continue
        a[[r, i]] = a[[i, r]]
        a[r] = a[r]/a[r, j]
        for i in range(r+1, 8):
            if a[i, j] != 0:
                a[i] = a[i]-a[r]*a[i, j]
        r += 1
    return r


def spectral(tables):
    require(tables.shape == (32, 464, 464), 'degree-six table')
    inv = matrix(tables[0]).inv()
    s = matrix(sum((i+1)*x for i, x in enumerate(tables)))*inv
    # A cyclic functional suffices even when the characteristic polynomial
    # has repeated factors. Every geometric point yields a common eigenvector.
    rng = random.Random(1791)
    v = M([[rng.randrange(p) for _ in range(464)]], p)
    u, rows = v, []
    for _ in range(464):
        rows += u.tolist()
        u = u*s
    krylov = M(rows, p)
    products = M([(v*matrix(y)).tolist()[0] for y in tables], p)*inv
    xx = products*krylov.inv()
    require(xx*krylov == products, 'cyclic reductions')
    d, basis, _ = slice_basis(DATA['marked'])
    a = M([q.entries() for q in basis], p).transpose()*xx
    pol = [flint.nmod_poly(list(map(int, r)), p) for r in a.tolist()]
    D = np.array(d.tolist(), dtype=int).astype(object)
    o, eye = np.zeros((4, 4), int), np.eye(4, dtype=int)
    J = np.block([[o, eye], [-eye, o]]).astype(object)
    out = Counter()
    for f, e in s.charpoly().factor()[1]:
        mod = flint.fmpz_mod_poly_ctx(p)(list(map(int, f.coeffs())))
        k = flint.fq_default_ctx(modulus=mod)
        y = np.array([k(list(map(int, (q % f).coeffs()))) for q in pol],
                     dtype=object).reshape((8, 8))
        n = y@D + J@D@y.T@J
        m = D@y + J@y.T@D@J
        b = n@n
        h = b@y
        require(field_rank(y.T@y) == field_rank(y@y.T) == 0, 'ordinary nullity')
        require(field_rank(n@y-y@m) == 0, 'intertwining')
        for c in [b, m@m]:
            require(field_rank(c) == field_rank(c@c) == 4, 'spectral splitting')
        require(field_rank(h) == field_rank(h+469*J@h@J) == 2, 'spectral chart')
        for sign in [-469, 469]:
            require(field_rank(h+sign*J@h) == field_rank(h+sign*h@J) == 1, 'halves')
        out[e, field_rank(y)] += f.degree()
    require(out == {(1, 3): 304, (2, 3): 32, (2, 2): 48}, 'support counts')
    print('factor multiplicity, rank, root count', sorted((*w, n) for w, n in out.items()))
    print('verified spectral obstruction on all 384 candidate tuples')


if __name__ == '__main__':
    print(sys.version.split()[0], platform.system(), platform.machine(), 'NumPy', np.__version__,
          'python-flint', flint.__version__, flush=True)
    require(p == 1009 and (469**2+1) % p == 0, 'field parameters')
    require(DATA['marked'] == (1, 5, 12, 70, 23, 68, 83, 37, 7, 11), 'marked datum')
    print('prime', p, 'datum', DATA['marked'], flush=True)
    spectral(split())

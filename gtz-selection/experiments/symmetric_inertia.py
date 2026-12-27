"""Exact, exhaustive audit of the block inertia formula. Standard library only.

Run python3 -IB experiments/symmetric_inertia.py. The three integer pairs
are the examples in symmetric_blocks.py. Divide both matrices by sqrt(den).
The direct calculation builds the entire selected Gram matrix and tests
strict positivity independently of the smaller inertia calculation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, lcm


def transpose(A):
    return [list(r) for r in zip(*A)]


def multiply(A, B):
    cols = transpose(B)
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in A]


def subtract(A, B):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(A, B)]


def inverse(A):
    """Gauss-Jordan elimination over Q, including row swaps."""
    d = len(A)
    H = [[Q(x) for x in row] + [Q(i == j) for j in range(d)]
         for i, row in enumerate(A)]
    for i in range(d):
        j = next(j for j in range(i, d) if H[j][i])
        H[i], H[j] = H[j], H[i]
        c = H[i][i]
        H[i] = [x/c for x in H[i]]
        for j in range(d):
            if i != j:
                c = H[j][i]
                H[j] = [x-c*y for x, y in zip(H[j], H[i])]
    return [r[d:] for r in H]


def inertia(A):
    """Return (positive, negative, zero) by exact symmetric congruences.

    Use 1-by-1 pivots of either sign. If the whole diagonal vanishes,
    a nonzero off-diagonal c gives the invertible block [[0,c],[c,0]].
    Multiply each Schur complement by a positive number to keep it integral.
    """
    assert A == transpose(A)
    scale = lcm(*(x.denominator for r in A for x in r))
    H = [[int(x*scale) for x in r] for r in A]
    p = m = 0
    while H:
        R = range(len(H))
        i = next((u for u in R if H[u][u]), None)
        if i is None:
            edge = next(((u, v) for u in R for v in range(u) if H[u][v]), None)
            if edge is None:
                return p, m, len(H)
            i, j = edge
            p += 1
            m += 1
            rest = [u for u in R if u != i and u != j]
            c = H[i][j]
            sign = 1 if c > 0 else -1
            H = [[abs(c)*H[u][v] - sign*(H[u][i]*H[j][v]+H[u][j]*H[i][v])
                  for v in rest] for u in rest]
        else:
            c = H[i][i]
            p += c > 0
            m += c < 0
            rest = [u for u in R if u != i]
            sign = 1 if c > 0 else -1
            H = [[abs(c)*H[u][v] - sign*H[u][i]*H[i][v]
                  for v in rest] for u in rest]
        g = gcd(*(x for r in H for x in r))
        if g > 1:
            H = [[x//g for x in r] for r in H]
    return p, m, 0


def descartes(A):
    """Independent inertia check via coefficients of det(xI+A)."""
    scale = lcm(*(x.denominator for r in A for x in r))
    H = [[int(x*scale) for x in r] for r in A]
    n = len(H)
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    coeffs = [1]
    for k in range(1, n+1):
        F = multiply(H, E)
        c, rem = divmod(sum(F[i][i] for i in range(n)), k)
        assert rem == 0
        coeffs.append(c)
        E = [[c*(i == j)-x for j, x in enumerate(r)] for i, r in enumerate(F)]
    assert all(x == 0 for r in E for x in r)
    nz = [c for c in coeffs if c]
    neg = sum(x*y < 0 for x, y in zip(nz, nz[1:]))
    null = next(i for i, c in enumerate(reversed(coeffs)) if c)
    return n-neg-null, neg, null


def positive(A):
    """Sylvester's strict criterion via fraction-free leading minors."""
    H = [row.copy() for row in A]
    last = 1
    for i, row in enumerate(H):
        c = row[i]
        if c <= 0:
            return False
        for j in range(i+1, len(H)):
            for k in range(j, len(H)):
                x, rem = divmod(c*H[j][k] - row[j]*row[k], last)
                assert rem == 0
                H[j][k] = x
        last = c
    return True


def local_data(a, b, den, floor):
    d = len(a[0])
    c = subtract(b, a)
    data = {}
    for mask in range(1 << len(a)):
        S = [i for i in range(len(a)) if mask & (1 << i)]

        def gram(x, y):
            return [[Q(sum(x[h][i]*y[h][j] for h in S), den)
                     for j in range(d)] for i in range(d)]

        H = gram(a, a)
        for j in range(d):
            H[j][j] -= floor
        pos, neg, null = inertia(H)
        assert descartes(H) == (pos, neg, null)
        assert not null, ("local eigenvalue at floor", mask, floor)
        G = inverse(H)
        assert multiply(G, H) == [[int(i == j) for j in range(d)] for i in range(d)]
        D = gram(a, c)
        F = multiply(G, D)
        K = subtract(gram(c, c), multiply(transpose(D), F))
        data[mask] = neg, G, F, K
    return data


def predicted(profile, data, d, t):
    """Compressed inertia of the shifted full matrix for a profile."""
    h = sum(m*data[s][0] for s, m in profile)

    def average(k):
        return [[sum(m*data[s][k][i][j] for s, m in profile)/t
                 for j in range(d)] for i in range(d)]

    G, F, K = map(average, (1, 2, 3))
    L = [[-int(i == j)-F[i][j] for j in range(d)] for i in range(d)]
    M = [x+y for x, y in zip(K, transpose(L))]
    M += [x+[-v for v in y] for x, y in zip(L, G)]
    pos, neg, null = inertia(M)
    assert descartes(M) == (pos, neg, null)
    result = (d*t-h+pos-d, h+neg-d, null)
    strict = h+neg == d and null == 0
    # Equivalently split off all contrasts first as in inertia.tex.
    contrasts = all(m == 1 or data[s][0] == 0 for s, m in profile)
    mean = sum(data[s][0] for s, _ in profile)+neg == d and null == 0
    assert strict == (contrasts and mean)
    return result, strict


def audit(a, b, den, t, floors):
    d = len(a[0])
    n = d*t
    assert len(a) == len(b) == 2*d
    for A in a, b:
        assert multiply(transpose(A), A) == [[den*(i == j) for j in range(d)]
                                              for i in range(d)]
    # Z0 = t sqrt(den) Z. Row labels are consecutive within each block.
    Z0 = [[t*(i == j)*a[r][l] + b[r][l]-a[r][l]
           for j in range(t) for l in range(d)]
          for i in range(t) for r in range(2*d)]
    scale = t*t*den
    assert all(2*sum(x*x for x in r) == scale for r in Z0)
    assert multiply(transpose(Z0), Z0) == [[scale*(i == j) for j in range(n)]
                                            for i in range(n)]
    print(f"d={d} t={t} den={den} full order={n} compressed order={2*d}")
    for floor in floors:
        assert floor > 0
        data = local_data(a, b, den, floor)
        predictions = {}
        count = passed = shifted_singular = boundary = 0
        for I in combinations(range(2*n), n):
            masks = [0]*t
            for i in I:
                block, row = divmod(i, 2*d)
                masks[block] |= 1 << row
            profile = tuple(sorted(Counter(masks).items()))
            rows = [Z0[i] for i in I]
            H = multiply(transpose(rows), rows)
            H = [[floor.denominator*x-scale*floor.numerator*(i == j)
                  for j, x in enumerate(r)] for i, r in enumerate(H)]
            direct = positive(H)
            if profile not in predictions:
                predictions[profile] = predicted(profile, data, d, t)
                assert predictions[profile][0] == inertia(H), (profile, floor)
            (pos, neg, null), test = predictions[profile]
            assert direct == test == (pos == n), (I, floor, direct, test)
            count += 1
            passed += direct
            shifted_singular += null > 0
            boundary += null > 0 and neg == 0
        assert count == comb(2*n, n)
        print(f"  lambda={floor} profiles={len(predictions)} selections={count}"
              f" pass={passed} fail={count-passed} shifted_singular={shifted_singular}"
              f" minimum_equals_lambda={boundary}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    assert inertia([[0, -3, 2], [-3, 0, 1], [2, 1, 0]]) == (2, 1, 0)
    assert inertia([[0, 0, 0], [0, 0, 2], [0, 2, 0]]) == (1, 1, 1)
    # The additional 1/6 and 1/18 floors give exact equality on some
    # selections while keeping every local H invertible.
    audit([[1, 0], [1, 0], [0, 1], [0, 1]],
          [[1, 0], [0, 1], [1, 0], [0, -1]], 2, 3, [Q(1, 13), Q(1, 6), Q(1, 3)])
    audit([[3, 4], [-4, 3], [5, 0], [0, 5]],
          [[0, -5], [5, 0], [-3, 4], [4, 3]], 50, 4, [Q(1, 17), Q(1, 4)])
    audit([[2, 1], [-1, 2], [3, 2], [-2, 3]],
          [[4, 1], [-1, 4], [1, 0], [0, 1]], 18, 3, [Q(1, 13), Q(1, 18), Q(1, 3)])
    print("Full inertia checked once per profile. Strict positivity checked for every selection.")
    print("All exact tests passed, including coefficient sign changes and the contrast split.")

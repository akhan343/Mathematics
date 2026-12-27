#!/usr/bin/env python3
"""Exact spot checks for completion.tex. Run python3 -IB experiments/half_test.py.

Build the rational projection directly, without choosing an orthonormal
basis for the kernel. Report exhaustive counts separately from samples.
The spectral tests use integer principal minors and include singular sets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from operator import mul


def projection(k, L, m, d, rows):
    """Each parent label (u,a) means a*e_u/sqrt(k*L*d^2).

    Taking N/k = 1+m^2 makes the three coefficients c_i, alpha and
    delta integral multiples of 1/sqrt(scale). Return G=2*scale*W*W^t.
    """
    T, n = m*m+1, len(rows)
    N = k*T
    M = n*L*N
    D = M+2*N
    den = k*L*d
    scale = den*den*T
    assert 0 < k < n and min(L, m, d) > 0
    assert all(0 <= u < k for u, _ in rows)
    lengths = [[a*a for u, a in rows if u == v] for v in range(k)]
    assert all(sum(l) == k*L*d*d for l in lengths)
    # Any nonsingular parent selection has one vector on each axis.
    B = Q(k*L*d*d, n*min(map(max, lengths)))
    b_equal = 2*(M*B-1)/(1+Q((2*N+k)*n, M))
    b_small = Q(T*(T-1))
    assert b_equal > 0
    # The repeated labels within each group are ordered by source row.
    A = [(j, u, a) for j in range(N) for u, a in rows for _ in range(L)]
    assert all(a*a*L*N <= scale for _, _, a in A)
    assert all(sum(a*a for j, _, a in A if j == g)*T == scale for g in range(N))
    assert all(sum(a*a for _, u, a in A if u == v) == scale for v in range(k))
    # Sparse coordinates in (y,z,w), in the order R pairs, P pairs, Q pairs.
    signs = (1, -1)
    F = [{g: s*abs(a)} for g, _, a in A for s in signs]
    F += [{j: m*den, N+j: s*den} for j in range(N) for s in signs]
    F += [{N+j: m*den, 2*N+j % k: s*den} for j in range(N) for s in signs]
    G = [[sum(x*v.get(q, 0) for q, x in u.items()) for v in F] for u in F]
    # The x_i functionals on ker A^t have Gram I-A*A^t.
    for i in range(2*M):
        _, u, a = A[i//2]
        for j in range(2*M):
            _, v, b = A[j//2]
            G[i][j] += scale*(i//2 == j//2) - a*b*(u == v)
    assert len(G) == 2*D and all(G[i][i] == scale for i in range(2*D))
    assert all(list(col) == row for col, row in zip(zip(*G), G))
    for i, row in enumerate(G):
        for j in range(i+1):
            assert sum(map(mul, row, G[j])) == 2*scale*row[j]
    # Projection with trace D. Pair distances below are squared.
    distances = [Q(scale-G[2*i][2*i+1], scale) for i in range(D)]
    assert max(distances) == Q(2, T) and sum(distances) == 6*k
    print(f"n={n} k={k} L={L} N={N} M={M} D={D} rows={rows} / sqrt({k*L*d*d})")
    print(f"  G={2*scale} W W^t, W W^t projection rank {D}, diagonal 1/2,"
          f" pair distances^2 max {max(distances)}, sum {sum(distances)}")
    print(f"  B={B}  b_I(a=k)>={b_equal}  b_I(a<k)>={b_small}"
          f"  transfer b(W)/(2D)>={min(b_small, b_equal)/(2*D)}")
    return N, M, G, scale, b_equal, b_small


def positive(G, indices, shift=Q(0)):
    """Sylvester's criterion for G[indices]-shift*I, exact Bareiss pivots."""
    a, b = shift.numerator, shift.denominator
    H = [[G[i][j]*b for j in indices] for i in indices]
    for i, row in enumerate(H):
        row[i] -= a
    last = 1
    for t, row in enumerate(H):
        p = row[t]
        if p <= 0:
            return False
        for i in range(t+1, len(H)):
            r = H[i]
            q = row[i]
            for j in range(i, len(H)):
                v, rem = divmod(r[j]*p-q*row[j], last)
                assert rem == 0
                r[j] = v
        last = p
    return True


def blocks(count, copies):
    """Quotient by permutations within copies and one simultaneous sign flip.

    R signs interchange under x -> -x up to a row sign. P signs interchange
    under (z,w) -> (-z,-w) up to Q row signs. Q signs interchange under
    w -> -w. Thus the three reductions may be applied independently.
    """
    flip = (0, 2, 1, 3)
    patterns = list(combinations_with_replacement(range(4), copies))
    weight = {p: factorial(copies)//prod(factorial(t) for t in Counter(p).values())
              for p in patterns}
    flipped = {p: tuple(sorted(flip[x] for x in p)) for p in patterns}
    for seq in product(patterns, repeat=count):
        other = tuple(flipped[p] for p in seq)
        if seq <= other:
            yield (sum(seq, ()), (1+(seq < other))*prod(weight[p] for p in seq))


def verify_generators(G, M, N, L):
    """Check each symmetry used in blocks() on the actual integer matrix."""
    labels = range(len(G))

    def check(perm, signs):
        for i in labels:
            assert all(G[perm[i]][perm[j]] == signs[i]*signs[j]*G[i][j] for j in labels)

    for start in range(0, M, L):
        for i in range(start, start+L-1):
            perm = list(labels)
            a = 2*i
            perm[a:a+4] = perm[a+2:a+4] + perm[a:a+2]
            check(perm, [1]*len(G))
    for start, stop, negate in ((0, M, range(M)), (M, M+N, range(M+N, M+2*N)),
                                (M+N, M+2*N, ())):
        check([i ^ int(start <= i//2 < stop) for i in labels],
              [-1 if i//2 in negate else 1 for i in labels])


def exhaustive(N, M, L):
    D = M+2*N
    if L == 1:
        # Brute force, including all singular sets.
        for I in combinations(range(2*D), D):
            masks = [0]*D
            for i in I:
                masks[i//2] |= 1 << (i % 2)
            yield tuple(masks), 1
        return
    size = (0, 1, 1, 2)
    aux = defaultdict(list)
    for (P, wp), (Qm, wq) in product(blocks(N, 1), repeat=2):
        aux[sum(size[t] for t in P+Qm)].append((P+Qm, wp*wq))
    for R, w in blocks(M//L, L):
        for pq, v in aux[D-sum(size[t] for t in R)]:
            yield R+pq, w*v


def samples(k, L, N, rows):
    """Structured rank tests covering sparse, nonsparse and missed-label cases."""
    n = len(rows)
    M = L*N*n
    D = M+2*N
    assert k in (1, 2)
    # Choose R signs giving independent group contributions along the axes.
    base = [1 if (a >= 0) != bool(u*(g % 2)) else 2
            for g in range(N) for u, a in rows for _ in range(L)] + [1]*(2*N)
    yield tuple(base), 1
    v = base.copy()
    v[M], v[M+N] = 0, 3
    yield tuple(v), 1
    for a in range(1, k+2):
        v = base.copy()
        for j in range(a):
            v[j*L] = 0
            v[M+N+j] = 3
        yield tuple(v), 1
    # Additional a=k case with a singular missed matrix.
    if k == 2 or rows[-1][1] == 0:
        v = base.copy()
        v[M-k:M] = [0]*k
        v[M+N:M+N+k] = [3]*k
        yield tuple(v), 1
    v = base.copy()
    v[:2] = [3, 3]
    v[M:M+2] = [0, 0]
    assert len(v) == D
    yield tuple(v), 1


def audit(k, L, m, d, rows, complete):
    N, M, G, scale, b_equal, b_small = projection(k, L, m, d, rows)
    D = M+2*N
    if complete and L > 1:
        verify_generators(G, M, N, L)
    sets = exhaustive(N, M, L) if complete else samples(k, L, N, rows)
    singular, invertible, occupancy = Counter(), Counter(), Counter()
    reps = 0
    # Independently bracket the largest attainable squared least singular
    # value on a dyadic grid. This is separate from the transfer tests.
    grid, lo = 4096, 0
    for masks, multiplicity in sets:
        I = tuple(2*i+s for i, t in enumerate(masks) for s in (0, 1) if t & (1 << s))
        assert len(I) == D and multiplicity > 0
        R = masks[:M]
        a, h = R.count(0), R.count(3)
        occupancy[a, h] += multiplicity
        assert sum(i >= 2*M for i in I) == 2*N+a-h
        sparse = any(not masks[M+j] and 3 not in R[j*(M//N):(j+1)*(M//N)]
                     for j in range(N))
        case = ("a>k" if a > k else "a=k" if a == k else
                "a<k sparse" if sparse else "a<k dense")
        reps += 1
        if not positive(G, I):
            singular[case] += multiplicity
            continue
        invertible[case] += multiplicity
        assert a <= k
        b = b_equal if a == k else b_small
        assert not positive(G, I, 2*scale/b), (case, I, b)
        if complete and positive(G, I, Q(2*scale*(lo+1), grid)):
            winner = I
            lo, hi = lo+1, grid//2  # diagonal is 1/2
            while hi-lo > 1:
                mid = (lo+hi)//2
                if positive(G, I, Q(2*scale*mid, grid)):
                    lo = mid
                else:
                    hi = mid
    count = sum(singular.values()) + sum(invertible.values())
    print(f"  {'exhaustive' if complete else 'sample'}: {count} choices,"
          f" {reps} representatives")
    for case in sorted(singular.keys() | invertible.keys()):
        print(f"    {case:11s} singular {singular[case]:8d},"
              f" invertible {invertible[case]:8d}")
    if complete:
        assert count == comb(2*D, D) and lo > 0
        for a in range(M+1):
            for h in range(M+1-a):
                ways = comb(M, a)*comb(M-a, h)*2**(M-a-h)
                size = 2*N+a-h
                assert occupancy[a, h] == (ways*comb(4*N, size) if size >= 0 else 0)
        assert positive(G, winner, Q(2*scale*lo, grid))
        print(f"  exact bracket {Q(grid, lo+1)} <= b(W) < {Q(grid, lo)}")
        print(f"  upper bound witness (zero-based, R P Q, plus before minus) {winner}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print("Small auxiliary example with L=1 outside the theorem's L>=2 hypothesis")
    audit(1, 1, 1, 5, [(0, 3), (0, 4)], True)
    print("Examples within the theorem's hypotheses")
    audit(1, 2, 1, 5, [(0, 7), (0, 1)], True)
    audit(1, 4, 2, 5, [(0, 6), (0, 8)], False)
    audit(1, 2, 3, 5, [(0, 7), (0, 1), (0, 0)], False)
    audit(2, 2, 2, 5, [(0, -6), (1, 6), (1, 8), (0, 8)], False)
    print("All exact checks passed.")

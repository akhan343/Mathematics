"""Finite comparisons from asymptotic.tex on rational test matrices.

Use the original coordinates of a full rank A. Right multiplication by
(A^t A)^(-1/2) takes the target c A^t A to c I by congruence. Thus all
matrix comparisons can be tested over Q. The code verifies the Gram
identities, the rounding budget, and transfer for every selected basis.

As an additional test, compare *discrete* thresholds on a common grid.
For G_S = A_S^t A_S put
  k_A(S) = min { k in N : (k / GRID) G_S >= c A^t A },
  k_B(T) = min { k in N : (k / GRID) G_T >=   B^t B }.
Here >= denotes positive semidefinite order. All tests use exact arithmetic.
The grid minima are diagnostic values for the test matrices. They do not
evaluate t(r,n), which optimizes over all isometries in that dimension.
Run python3 -IB experiments/compress_check.py.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, lcm

GRID = 8


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def gram(rows, weights=None):
    r = len(rows[0])
    if weights is None:
        weights = [1] * len(rows)
    check(len(weights) == len(rows), "number of weights")
    return [[sum(w * a[i] * a[j] for w, a in zip(weights, rows))
             for j in range(r)] for i in range(r)]


def diff(s, X, t, Y):
    return [[s*x - t*y for x, y in zip(u, v)] for u, v in zip(X, Y)]


def psd(matrix):
    """Integer Schur tests with zero pivots. All matrices are symmetric."""
    while matrix:
        p = matrix[0][0]
        if p < 0:
            return False
        tail = matrix[0][1:]
        if p == 0:
            if any(tail):
                return False
            matrix = [v[1:] for v in matrix[1:]]
        else:
            matrix = [[p*x - v[0]*y for x, y in zip(v[1:], tail)]
                      for v in matrix[1:]]
    return True


def det(rows):
    """Cofactor expansion for square matrices of order at most four."""
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * a * det([v[:j] + v[j+1:] for v in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def dependence(A, weights):
    """Find a relation on the active outer products by rational reduction."""
    r = len(A[0])
    pivots = {}
    for index, row in enumerate(A):
        if not weights[index]:
            continue
        vec = [Q(row[i]*row[j]) for i in range(r) for j in range(i, r)]
        coeff = [Q(i == index) for i in range(len(A))]
        for j in range(len(vec)):
            x = vec[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [u/x for u in vec], [u/x for u in coeff]
                break
            old, relation = pivots[j]
            vec = [a-x*b for a, b in zip(vec, old)]
            coeff = [a-x*b for a, b in zip(coeff, relation)]
        else:
            return coeff if sum(coeff) >= 0 else [-a for a in coeff]
    return None


def compress(A, c):
    weights = [c] * len(A)
    target = gram(A, weights)
    while True:
        d = dependence(A, weights)
        if d is None:
            return weights
        check(sum(d) >= 0 and max(d) > 0, "positive step")
        old = weights
        t = min(w/x for w, x in zip(old, d) if x > 0)
        weights = [w-t*x for w, x in zip(old, d)]
        check(min(weights) >= 0 and sum(weights) <= sum(old), "mass")
        check(weights.count(0) > old.count(0), "support reduction")
        check(gram(A, weights) == target, "compression preserves the Gram matrix")


def threshold(G, target, scale):
    """Smallest integer k with k * scale * G >= target, for G positive definite."""
    def works(k):
        return psd(diff(k*scale, G, 1, target))

    lo, hi = 0, 1
    while not works(hi):
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if works(mid):
            hi = mid
        else:
            lo = mid
    check(works(hi) and not works(hi-1), "threshold bracket")
    return hi


def example(r):
    # Zero row, a rational basis, its pair sums, a duplicate, a negative
    # copy and a dense mixed row. The first D_r nonzero outer products
    # span all symmetric matrices, so compression starts above the cap.
    basis = [tuple(Q((i+1) if i == j else int(i+1 == j), j+2)
                   for j in range(r)) for i in range(r)]
    pairs = [tuple(x+y for x, y in zip(a, b))
             for a, b in combinations(basis, 2)]
    mixed = tuple(Q((-1)**j, j+3) for j in range(r))
    return [(Q(0),)*r] + basis + pairs + [basis[0], tuple(-x for x in basis[-1]), mixed]


def run(raw, n):
    r, m = len(raw[0]), len(raw)
    D = comb(r+1, 2)
    check(n >= D and min(m, n) > r, "comparison hypotheses")
    # Clear one common denominator for the whole design. All Gram
    # comparisons acquire the same positive scalar factor.
    den = lcm(*(x.denominator for row in raw for x in row))
    A = [tuple(int(x*den) for x in row) for row in raw]
    H = gram(A)
    check(det(H) > 0, "full column rank")
    c = Q(n+1-D, m)
    v = compress(A, c)
    q = sum(w > 0 for w in v)
    check(r <= q <= D and sum(v) <= n+1-D, "compressed mass budget")
    check(gram(A, v) == [[c*x for x in row] for row in H], "scaled target")
    copies = [i for i, w in enumerate(v) for _ in range(ceil(w))]
    check(len(copies) < sum(v)+q <= n+1, "strict ceiling bound")
    pad = n - len(copies)
    # Pad with original rows in reverse order, including discarded ones.
    copies.extend((m-1-j) % m for j in range(pad))
    B = [A[i] for i in copies]
    K = gram(B)
    check(len(B) == n and det(K) > 0, "padded rank")
    residual = [copies.count(i)-w for i, w in enumerate(v)]
    check(min(residual) >= 0, "rounding monotonicity")
    check(gram(A, residual) == diff(1, K, c, H), "exact slack decomposition")
    check(psd(diff(m, K, n+1-D, H)), "Gram domination")

    # Enumerate all original row sets. Store None exactly at singular sets.
    target_A = [[GRID*(n+1-D)*x for x in row] for row in H]
    target_B = [[GRID*x for x in row] for row in K]
    original = {}
    for S in combinations(range(m), r):
        rows = [A[i] for i in S]
        G = gram(rows)
        d = det(rows)
        check(det(G) == d*d, "square restriction determinant")
        original[S] = threshold(G, target_A, m) if d else None
    check(len(original) == comb(m, r), "original coverage")
    best_A = min(k for k in original.values() if k is not None)

    # Each lifted row set is visited. Reuse the PSD threshold when the
    # same original set occurs again with different physical copies.
    cache = {}
    total = nonsingular = 0
    for T in combinations(range(n), r):
        total += 1
        S = tuple(sorted(copies[j] for j in T))
        rows = [B[j] for j in T]
        check(sorted(rows) == sorted(A[i] for i in S), "row transfer")
        if len(set(S)) < r:
            check(len(set(rows)) < r, "singular repeated index")
            continue
        if original[S] is None:
            continue
        nonsingular += 1
        if S not in cache:
            G = gram(rows)
            check(G == gram([A[i] for i in S]), "restriction transfer")
            k = threshold(G, target_B, 1)
            check(psd(diff(k*m, G, 1, target_A)), "transferred PSD")
            cache[S] = k
        check(original[S] <= cache[S], "basis threshold comparison")
    check(total == comb(n, r) and nonsingular > 0, "lifted coverage")
    best_B = min(cache.values())
    check(best_A <= best_B, "best discrete thresholds")
    print(f"r={r} m={m} n={n} c={c} q={q} pad={pad} "
          f"lifted bases={nonsingular}/{total} grid minima={best_A},{best_B}")
    return pad, q, any(w.denominator > 1 for w in v), best_A, best_B, total, nonsingular


def main():
    totals = [0, 0]
    for r in range(1, 5):
        rows = example(r)
        D = comb(r+1, 2)
        for n in (max(D, r+1), D+len(rows)-1, D+2*len(rows)-1):
            pad, q, frac, _, _, total, bases = run(rows, n)
            check(q == D and frac, "full support and fractional rounding")
            check((pad == 0) == (n < len(rows)), "padding cases")
            totals[0] += total
            totals[1] += bases
        # A second family has exactly three identical copies of the
        # first basis vector, c = 1 and integer masses after compression.
        # Every basis uses one copy and all other directions. In basis
        # coordinates the full Gram matrix then has diagonal (3,1,...,1).
        small = rows[1:r+1] + [rows[1]]*2
        pad, q, frac, a, b, total, bases = run(small, D+len(small)-1)
        check(pad == D-1 and q == r and not frac, "low support design")
        check(a == GRID*3 and (r > 1 or a == b), "known grid optimum")
        totals[0] += total
        totals[1] += bases
    print("16 exact comparisons passed,", totals[1], "lifted bases among",
          totals[0], "row sets")


if __name__ == "__main__":
    main()

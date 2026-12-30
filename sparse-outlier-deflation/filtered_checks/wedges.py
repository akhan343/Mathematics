"""Exact, exhaustive adaptive selection and powered-Gram bridge checks."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from terminal import Meter
from reference import add, dot, eye, gram, integer_upper, inv, matvec, mul, psd, scale, transpose

FLOOR = Q(1, 256)
H, J = Q(2), 4*FLOOR
D = 2


def cases():
    yield "diagonal", eye(4), Q(64)
    yield "shared", [[1, 1, 1, 1], [1, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], Q(256)
    yield "cancellation", [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]], Q(64)
    yield "cycle", [[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [0, 0, 0, 1]], Q(64)


def law(p):
    for z in product((False, True), repeat=len(p)):
        yield z, prod(x if b else 1-x for x, b in zip(p, z, strict=True))


def rates(scores):
    """Round up to a power of one quarter, capped at one."""
    def rate(t):
        p = Q(1)
        while p/4 >= t:
            p /= 4
        return p
    return [rate(s/2 + FLOOR) for s in scores]


def weights(z, p):
    # Each inverse probability is a perfect square.
    from math import isqrt
    w = [isqrt(t.denominator) if a else 0 for a, t in zip(z, p, strict=True)]
    assert all(x*x*q == a for q, a, x in zip(p, z, w, strict=True))
    return w


def ridge(M, v):
    d = len(M[0])
    K = inv(add(gram(M, d), eye(d), v))
    return [dot(row, matvec(K, row)) for row in M]


def split(Y, v):
    """Return fixed and sampled parts of the tight variational split."""
    K = inv(add(gram(Y, len(Y)), eye(len(Y)), v))
    e, f = [], []
    for row in Y:
        x = matvec(K, row)
        w = matvec(Y, x)
        e.append(dot(w, w))
        f.append([v*xi**2 for xi in x])
    return e, transpose(f)


def sparse_products(X, left, right):
    # Count products before generating any pair.
    supports = [[c for c, x in enumerate(row) if x] for row in X]
    lhs = [[c for c in s if left[c]] for s in supports]
    rhs = [[d for d in s if right[d]] for s in supports]
    count = sum(len(a)*len(b) for a, b in zip(lhs, rhs, strict=True))
    meter, W = Meter(), {}
    for i, row in enumerate(X):
        for c in lhs[i]:
            for d in rhs[i]:
                x = meter.mul(left[c], row[c])
                y = meter.mul(row[d], right[d])
                W[c, d] = meter.add(W.get((c, d), Q(0)), meter.mul(x, y))
    assert sum(meter.counts.values()) == 4*count
    return W, count


def trial(name, X, v):
    X = [list(map(Q, row)) for row in X]
    n = len(X[0])
    Y = gram(X, n)
    S = [[j for j, x in enumerate(row) if x] for row in X]
    N = sum(map(len, S))
    score = ridge(Y, v)
    e, f = split(Y, v)
    a = [H*x + J for x in score]
    p = rates(score)
    assert all(e[i] + sum(f[c][i] for c in range(n)) == score[i] for i in range(n))
    assert all(0 < p[i] <= a[i] <= Q(1, D) for i in range(n))
    assert max(map(len, S)) <= D*D
    mixed = scale(0, eye(n))
    pair = scale(0, eye(n))
    qmean = [Q(0)]*n
    mass = expected = stopped = nonzeros = Q(0)
    paths = 0
    qtypes = set()
    for z, mz in law(p):
        left = weights(z, p)
        B = [[left[c]*x for x in row] for c, row in enumerate(Y)]
        conditional_scores = ridge(transpose(B), v)
        q = rates(conditional_scores)
        qtypes.add(tuple(q))
        for i in range(n):
            trial_score = e[i] + sum(left[c]**2*f[c][i] for c in range(n))
            assert conditional_scores[i] <= trial_score
            assert q[i] <= H*conditional_scores[i] + J
            qmean[i] += mz*q[i]
        for c in range(n):
            for i in range(n):
                mixed[c][i] += mz*z[c]*left[i]**2
                pair[c][i] += mz*z[c]*q[i]
        for y, my in law(q):
            paths += 1
            right = weights(y, q)
            W, count = sparse_products(X, left, right)
            for i in range(n):
                for j in range(n):
                    assert W.get((i, j), 0) == left[i]*Y[i][j]*right[j]
            mass += mz*my
            nonzeros += mz*my*sum(bool(x) for x in W.values())
            expected += mz*my*count
            if sum(z) <= 2 and sum(y) <= 2:
                stopped += mz*my*count
    assert mass == 1 and stopped <= expected
    for c in range(n):
        assert qmean[c] <= a[c]
        for i in range(n):
            assert mixed[c][i] == (1 if c == i else p[c])
            assert pair[c][i] <= p[c]*a[i] + H*(1-p[c])*f[c][i]
    assert expected == sum(pair[c][i] for s in S for c in s for i in s)
    independent = sum(p[c]*qmean[i] for s in S for c in s for i in s)
    sums = [sum(a[c] for c in s) for s in S]
    bound = sum(x*x+x for x in sums)
    assert nonzeros <= expected <= bound <= 2*N
    return dict(case=name, X=[[str(x) for x in row] for row in X], shift=str(v),
                paths=paths, second_rate_vectors=len(qtypes), p=list(map(str, p)),
                second_marginals=list(map(str, qmean)), nnz=N, total_mass=str(mass),
                expected_wedges=str(expected), expected_slots=str(4*expected),
                stopped_wedges=str(stopped), expected_nonzeros=str(nonzeros),
                independent_prediction=str(independent), bound=str(bound), linear_bound=2*N)


def bridge():
    """A rational J on noncommuting compressed and uncompressed dual Grams."""
    X = [[Q(z) for z in row] for row in [[3, 1, 0, 0], [0, 1, 1, 0],
                                        [0, 0, 1, 1], [0, 0, 0, 1]]]
    u = Q(4)
    Y = gram(X, 4)
    R = Y[:3]
    W = [row[:2] for row in R]
    true = add(mul(R, transpose(R)), eye(3), u*u)
    G = add(mul(W, transpose(W)), eye(3), u*u)
    assert mul(true, G) != mul(G, true)
    from reference import sandwich
    assert sandwich(add(gram(Y, 4), eye(4), u*u), add(gram(R, 4), eye(4), u*u))
    assert sandwich(true, G)
    terms = []
    t = u*u
    coeff = 2*u
    Jmat = scale(0, eye(3))
    while True:
        terms.append(str(t))
        Jmat = add(Jmat, inv(add(G, eye(3), t)), coeff)
        if t >= sum(G[i][i] for i in range(3)) + u*u:
            break
        t *= 16
        coeff *= 8
    assert psd(Jmat, strict=True) and mul(G, Jmat) == mul(Jmat, G)
    JT = mul(Jmat, R)
    A = add(Y, eye(4), u)
    B = add(gram(JT, 4), eye(4), u)
    dual = add(mul(JT, transpose(JT)), eye(3), u)
    scaled = mul(mul(Jmat, dual), Jmat)
    bounds = dict(primal_upper=integer_upper(B, A), primal_reverse=integer_upper(A, B),
                  dual_upper=integer_upper(scaled, eye(3)), dual_reverse=integer_upper(eye(3), scaled))
    return dict(shift=str(u), quadrature=terms, **bounds)


def diagonal_gap(j):
    """A dyadic family where products of unconditional marginals fail."""
    p = Q(1, 4**j)
    # If the first selector is live, the second rate is 1.
    # If the first selector is absent, the second rate is p squared.
    a, f = p, p*(1-p)
    total = mean = joint = Q(0)
    for z, mz in law([p]):
        q = Q(1) if z[0] else p**2
        assert 0 < q <= a + z[0]*f/p and 0 <= f <= a
        for y, my in law([q]):
            total += mz*my
            mean += mz*my*y[0]
            joint += mz*my*y[0]*z[0]
    assert total == 1 and joint == p
    assert joint > 2*a**2 and joint <= 2*a**2+a
    return dict(p=str(p), joint=str(joint), marginal_product=str(p*mean),
                underestimate_factor=str(joint/(p*mean)))


def results():
    return dict(gram_cases=[trial(*c) for c in cases()], bridge=bridge(),
                diagonal_gap=[diagonal_gap(j) for j in (1, 2, 4, 8, 16, 32)])


if __name__ == "__main__":
    import json
    print(json.dumps(results(), indent=2))

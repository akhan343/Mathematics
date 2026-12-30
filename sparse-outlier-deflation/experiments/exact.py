"""Independent rational cross-checks. Uses only the Python standard library."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
from random import Random

zero, one = Q(0), Q(1)
ops = bits = 0


def add(a, b):
    global ops
    ops += 1
    return a+b


def sub(a, b):
    global ops
    ops += 1
    return a-b


def mul(a, b):
    global ops
    ops += 1
    return a*b


def div(a, b):
    global ops
    ops += 1
    assert b
    return a/b


def eye(n, w=one):
    return [[w if i == j else zero for j in range(n)] for i in range(n)]


def tr(A):
    return list(map(list, zip(*A)))


def dot(x, y):
    assert len(x) == len(y)
    s = zero
    for a, b in zip(x, y):
        if a and b:
            s = add(s, mul(a, b))
    return s


def mv(A, x):
    return [dot(row, x) for row in A]


def mm(A, B):
    Bt = tr(B)
    return [mv(Bt, row) for row in A]


def minus(x, y):
    return list(map(sub, x, y))


def axpy(x, a, y):
    return [add(u, mul(a, v)) for u, v in zip(x, y)]


def scale(x, d):
    return [div(z, d) for z in x]


def shift(M, w):
    C = [row[:] for row in M]
    for i, row in enumerate(C):
        row[i] = add(row[i], w)
    return C


def inverse(A):
    n = len(A)
    B = [a[:] + b for a, b in zip(A, eye(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if B[i][j])
        B[j], B[i] = B[i], B[j]
        B[j] = scale(B[j], B[j][j])
        for i in range(n):
            if i != j and B[i][j]:
                B[i] = axpy(B[i], -B[i][j], B[j])
    return [row[n:] for row in B]


def cg(M, b, P, check, cap):
    x = [zero]*len(b)
    r = b[:]
    if check(x):
        return x, 0
    d = P(r)
    rho = dot(d, r)
    for j in range(1, cap+1):
        t = M(d)
        den = dot(d, t)
        assert den > 0 and rho > 0
        a = div(rho, den)
        x, r = axpy(x, a, d), axpy(r, -a, t)
        if check(x):
            return x, j
        z = P(r)
        eta = dot(z, r)
        d = axpy(z, div(eta, rho), d)
        rho = eta
    raise AssertionError("exact residual nonzero at cap")


def dual(A, b, k):
    """Independent coordinate peeling and dual CG, stopping at exact solution."""
    n = len(A)
    d = 1
    while True:
        remaining = {(i, j):A[i][j] for i in range(n) for j in range(n) if A[i][j]}
        layers = []
        for _ in range(2*(2*n).bit_length()):
            old = len(remaining)
            for side in [1, 0]:
                deg = [0]*n
                for pair in remaining:
                    deg[pair[side]] += 1
                L = {}
                for pair in list(remaining):
                    if deg[pair[side]] <= d:
                        i, j = pair[1-side], pair[side]
                        L.setdefault(i, [zero]*n)[j] = remaining.pop(pair)
                if L:
                    layers.append((side, L))
            if old == len(remaining):
                break
        if not remaining:
            break
        d *= 2
    Ft, G, beta = [], [], zero
    for side, layer in layers:
        energy = {i:dot(row, row) for i, row in layer.items()}
        m = zero
        for i, row in layer.items():
            if sum(w >= energy[i] for w in energy.values()) <= 2*d*k:
                Ft.append(eye(n)[i] if side else row)
                G.append(row if side else eye(n)[i])
            else:
                m = max(m, energy[i])
        beta = add(beta, m)
    beta = mul(mul(beta, d), len(layers))
    assert len(Ft) <= 2*k*d*len(layers)
    info = dict(d=d, layers=len(layers), core=len(G), beta=str(beta))
    if not beta:
        return mv(inverse(A), b), dict(**info, iterations=0)
    if G:
        T = mm(Ft, tr(Ft))
        B = inverse(shift(mm(T, mm(G, tr(G))), beta))
        def apply(y):
            z = mv(B, mv(T, mv(G, y)))
            return scale(minus(y, mv(tr(G), z)), beta)
    else:
        def apply(y):
            return scale(y, beta)
    def solution(y):
        return apply(mv(tr(A), y))
    def D(y):
        return mv(A, solution(y))
    y, it = cg(D, b, lambda r:r, lambda q:D(q)==b, n)
    x = solution(y)
    # This separate dense inverse test is excluded from the solver ledger.
    global ops
    used = ops
    L = mm(tr(Ft), G) if G else eye(n, zero)
    assert [apply(e) for e in eye(n)] == tr(inverse(shift(mm(tr(L), L), beta)))
    ops = used
    return x, dict(**info, iterations=it)


def characteristic(A):
    """Faddeev–LeVerrier, descending coefficient order."""
    n = len(A)
    C, coeff = eye(n), [one]
    for t in range(1, n+1):
        M = mm(A, C)
        trace = zero
        for i, row in enumerate(M):
            trace = add(trace, row[i])
        z = div(-trace, t)
        coeff.append(z)
        C = shift(M, z)
    assert not any(map(any, C))
    return coeff


def gcd(p, q):
    while q:
        r = p[:]
        while len(r) >= len(q):
            a = div(r[0], q[0])
            r[:len(q)] = axpy(r[:len(q)], -a, q)
            while r and r[0] == 0:
                r.pop(0)
        p, q = q, r
    return scale(p, p[0])


def recover(M, k):
    m = 2*k+1
    assert m <= len(M)
    p = characteristic([row[:m] for row in M[:m]])
    for _ in range(k):
        q = [mul(c, len(p)-1-i) for i, c in enumerate(p[:-1])]
        p = gcd(p, q)
    assert len(p) > 1
    return div(-p[1], len(p)-1)


def osnap_fixture(n, k, rng):
    global bits
    b = (max(1, 2*k)-1).bit_length()
    S = [[zero]*n for _ in range(4*(1<<b))]
    for j in range(n):
        for t in range(4):
            bits += b+1
            S[(t<<b)+rng.getrandbits(b)][j] = one if rng.getrandbits(1) else -one
    return S


def principal(W):
    I = []
    X = [row[:] for row in W]
    for j in range(len(X)):
        if X[j][j]:
            assert X[j][j] > 0
            I.append(j)
            col = [row[j] for row in X]
            u = scale(col, col[j])
            for i in range(len(X)):
                if col[i]:
                    X[i] = axpy(X[i], -col[i], u)
    assert not any(map(any, X))
    return I


def holden(A, b, k, spd, seed):
    n = len(A)
    rng = Random(seed)
    M, y = (A, b) if spd else (mm(tr(A), A), mv(tr(A), b))
    alpha = recover(M, k)
    R = shift(M, -alpha)
    S = osnap_fixture(n, k, rng)
    F0 = mm(R, tr(S))
    W0 = mm(S, F0)
    I = principal(W0)
    r = len(I)
    assert r <= k
    if not r:
        return scale(y, alpha), dict(shift=str(alpha), core=r, iterations=0)
    F = [[row[j] for j in I] for row in F0]
    W = [[W0[i][j] for j in I] for i in I]
    T = osnap_fixture(n, k, rng)
    G = mm(T, F)
    V = mm(tr(G), G)
    P = inverse([axpy(scale(v, 4), alpha, w) for v, w in zip(V, W)])
    def K(x):
        return axpy(mv(tr(F), mv(F, x)), alpha, mv(W, x))
    def solution(z):
        return scale(minus(y, mv(F, z)), alpha)
    z, it = cg(K, mv(tr(F), y), lambda x:mv(P, x),
               lambda x:mv(A, solution(x))==b, r)
    return solution(z), dict(shift=str(alpha), core=r, iterations=it)


def fixtures():
    for n, r, k in [(9, 1, 1), (13, 2, 3), (16, 4, 4)]:
        for miss in (False, True):
            M = eye(n, Q(3, 2))
            for t in range(r):
                i = (n-1-t if miss else t)
                j = (n-1-r-t if miss else t+r)
                M[i][i] += t+1
                M[j][j] += 4*(t+1)
                M[i][j] = M[j][i] = Q(2*(t+1))
            # For shift recovery, miss=True puts each spike at the far end.
            for spd in (True, False):
                A = M if spd else M[1:]+M[:1]
                yield f"flat_{n}_{r}_{miss}_{spd}", A, k, spd, True
    for n in (8, 12, 16):
        for transpose in (True, False):
            A = eye(n)
            for i in range(n):
                A[i][i] = Q(4+i, 4)
            A[0][0], A[1][1] = Q(29), Q(13)
            for j in range(2, n):
                A[j%2][j] = Q(4-j, 7)
            yield f"star_{n}_{transpose}", tr(A) if transpose else A, 2, False, False
    A = eye(8, Q(5))
    yield "tie_all", A, 1, True, False
    yield "zero_budget", A, 0, True, False
    yield "direct", A, 5, True, False
    R = eye(10, Q(2))
    R[9][9] = Q(100)
    yield "miss_all", R, 3, True, False


def main():
    global ops, bits
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path('results'))
    dest = parser.parse_args().out
    dest.mkdir(parents=True, exist_ok=True)
    rows = []
    for j, (tag, A, k, spd, flat) in enumerate(fixtures()):
        n = len(A)
        b = [Q(2*i-n-1, 3) for i in range(n)]
        for method in ['dual', 'cgls'] + (['holden'] if flat else []):
            ops = bits = 0
            if method == 'dual':
                x, details = dual(A, b, k)
            elif method == 'cgls':
                x, it = cg(lambda z:mv(tr(A), mv(A, z)), mv(tr(A), b),
                           lambda r:r, lambda z:mv(A,z)==b, n)
                if flat:
                    assert it <= k+1
                details = dict(iterations=it)
            else:
                x, details = holden(A, b, k, spd, 20261229+j)
                assert Q(details["shift"]) == (Q(3,2) if spd else Q(9,4))
            assert mv(A, x) == b
            rows.append(dict(case=tag, method=method, n=n, k=k, ops=ops, random_bits=bits,
                             residual_squared="0", **details))
    (dest/'exact.json').write_text(json.dumps(rows, indent=2)+'\n')
    print(len(rows), 'exact rational solves checked')


if __name__ == "__main__":
    main()

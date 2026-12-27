"""Exact gradient certificates on a ten-triangle projective-plane pattern.

Run python3 -IB experiments/dualstress_projective.py from the project root.
No numerical solver is used here. For the separate LP discovery step see
dualstress_projective_make.py.
"""
from itertools import permutations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2pentad import EDGES, PENTA, HEXA


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Exponents in six variables are stored in six base-16 digits. All polynomial
# arithmetic below has total degree at most 12, so adding keys has no carries.
E = tuple(16**i for i in range(6))


def digit(key, i):
    return (key // E[i]) % 16


def clean(d):
    return {k: v for k, v in d.items() if v}


def add(*parts):
    out = {}
    for c, f in parts:
        for k, a in f.items():
            out[k] = out.get(k, 0)+c*a
    return clean(out)


def total(values):
    return add(*((1, f) for f in values))


def degree(f):
    k = next(iter(f))
    return sum(digit(k, i) for i in range(6))


def mul(f, g):
    if not f or not g:
        return {}
    require(degree(f)+degree(g) <= 12, "degree bound")
    out = {}
    for i, a in f.items():
        for j, b in g.items():
            out[i+j] = out.get(i+j, 0)+a*b
    return clean(out)


def square(f):
    return mul(f, f)


def quotient(f, g):
    """Exact integer polynomial division by a single homogeneous divisor."""
    lead = max(g)
    h = {}
    p = dict(f)
    while p:
        top = max(p)
        require(all(digit(top, i) >= digit(lead, i) for i in range(6)),
                "polynomial remainder")
        c, r = divmod(p[top], g[lead])
        require(not r, "coefficient remainder")
        k = top-lead
        h[k] = c
        for b, z in g.items():
            p[k+b] = p.get(k+b, 0)-c*z
            if not p[k+b]:
                del p[k+b]
    require(mul(h, g) == f, "division check")
    return h


def swap(f):
    return {(k % 4096)*4096+(k // 4096): v for k, v in f.items()}


def derivative(f, i):
    return {k-E[i]: a*digit(k, i) for k, a in f.items() if digit(k, i)}


def expressions():
    """Construct quadratics Q, quartics R, and the objective polynomials S,D."""
    h = [{k: 1} for k in E[:3]]
    u = [{k: 1} for k in E[3:]]
    sh = total(h)
    H = add((1, square(sh)), (-2, total(square(z) for z in h)))
    U = swap(H)
    t = [add((1, sh), (-2, z)) for z in h]
    t += [add((2, z), (-1, y)) for z, y in zip(u, t)]
    require(len(t) == 6, "coordinate length")
    diag = [add((1, H), (1, square(v))) for v in t]

    def conference(i, j):
        if j < 3:
            return -1
        if i >= 3:
            return 1
        return -1 if j-i == 3 else 1

    edges = [add((conference(i, j), H), (1, mul(t[i], t[j]))) for i, j in EDGES]
    # A cycle contributes the same product regardless of starting vertex.
    cache = {}

    def word(w):
        w = tuple(sorted(w))
        if w not in cache:
            z = {0: 1}
            for i in w:
                z = mul(z, edges[i])
            cache[w] = z
        return cache[w]

    def cycles(words, n):
        numerator = add(*((c, word(w)) for c, w in words))
        return quotient(numerator, add((-n, mul(square(H), H))))

    F = [cycles(w, 32) for w in PENTA]
    A = [cycles(w, 64) for w in HEXA]
    X = [mul(z, v) for z, v in zip(diag, F)]
    S = quotient(total(X), add((4, H)))
    B = [add((1, S), (-1, quotient(total((v, a)), H))) for v, a in zip(X, A)]
    L = quotient(total((square(A[0]), mul(F[0],
                  total(mul(f, square(y)) for f, y in zip(F[1:], edges[:5]))))), square(H))
    D = add((1, L), (-1, square(S)))
    require(swap(S) == S and swap(D) == D, "complementary symmetry")
    require(B == list(map(swap, B[3:]+B[:3])), "complementary masses")
    # The pentad on the last triple with smallest h_i is strictly positive.
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        def term(j, k):
            return mul(add((1, h[j]), (-1, h[i])),
                       total((mul(square(u[j]), u[k]), mul(mul(h[i], h[j]), u[j]))))
        require(F[3+i] == total((term(j, k), term(k, j),
                mul(square(h[i]), total((mul(u[j], u[k]), mul(h[j], h[k])))))),
                "sign of pentads")
    Q = [H, U]+[add((1, mul(u[i], u[j])), (-1, mul(h[k], u[i])),
                    (1, mul(h[j], h[k]))) for i, j, k in permutations(range(3))]
    R = F+list(map(swap, F))+B+[S]
    require([degree(v) for v in Q+R+[D]] == [2]*8+[4]*19+[8], "homogeneity")
    return Q, R, S, D


def orders():
    """One order per orbit under simultaneous permutations and interchange."""
    for p in permutations(range(6)):
        if p[0] == 0 and (p[1] in (1, 4) or (p[1] == 3 and p[2] in (1, 4))):
            yield p


def replace(f, i, j):
    """Substitute z_i <- z_i+z_j."""
    out = {}
    for m, a in f.items():
        d = digit(m, i)
        for l in range(d+1):
            w = m+l*(E[j]-E[i])
            out[w] = out.get(w, 0)+comb(d, l)*a
    return clean(out)


def ordered(f, p):
    """Substitute x_{p_j} = z_{p_0}+...+z_{p_j}."""
    for j in range(5, 0, -1):
        f = replace(f, p[j], p[j-1])
    return f


def rows(p, forms):
    Q, R, S, D = forms
    def change(polys):
        return [ordered(f, p) for f in polys]

    # Differentiate in unrestricted variables before changing coordinates.
    return (change(Q), change(R),
            change(derivative(D, i) for i in range(6)),
            change(derivative(S, i) for i in range(6)))


def audit_cone(p, data, forms):
    Q, R, dD, dS = rows(p, forms)
    direction, certD, certS = data
    require(len(direction) == 6 and all(type(t) is int for t in direction),
            "gradient direction")

    def test(derivatives, cert, degree_used):
        residual = add(*zip(direction, derivatives))
        for j, mon, coefficient in cert:
            require(type(j) is int and 0 <= j < len(Q)+len(R), "constraint")
            require(type(coefficient) is int and coefficient > 0, "coefficient")
            require(all(c in '012345' for c in mon), "monomial")
            k = sum(E[int(c)] for c in mon)
            term = (Q+R)[j]
            require(len(mon)+degree(term) == degree_used, "term degree")
            for key, value in term.items():
                residual[key+k] = residual.get(key+k, 0)-coefficient*value
        require(all(v >= 0 for v in residual.values()), (p, "residual"))
        return residual.get(degree_used*E[p[0]], 0) > 0

    strictD = test(dD, certD, 7)
    test(dS, certS, 3)
    require(strictD, "strict leading term")
    return len(certD)+len(certS)


def run():
    from dualstress_projective_data import CERTIFICATES
    forms = expressions()
    group = [tuple((i+shift) % 6 for i in p+tuple(j+3 for j in p))
             for p in permutations(range(3)) for shift in (0, 3)]
    covered = {tuple(g[i] for i in p) for p in orders() for g in group}
    require(covered == set(permutations(range(6))), "order coverage")
    total = 0
    for p in orders():
        name = ''.join(map(str, p))
        total += audit_cone(p, CERTIFICATES[name], forms)
    print("Projective polynomial identities verified")
    print("Orders", len(covered), "representatives", len(list(orders())))
    print("Nonnegative multiplier terms", total)


if __name__ == "__main__":
    run()

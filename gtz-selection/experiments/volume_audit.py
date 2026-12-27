"""Independent exact checks of the cubic inequalities and quartic transfer.

Use symmetric coordinates for the tensor calculation. Check both sets of five
Bernstein arrays by interpolation, then subdivide by de Casteljau's rule.
This script does not import the certificate generator.
"""

import re
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path


class Poly(dict):
    """Sparse rational polynomials. Each key is a sorted word in the variables."""

    @staticmethod
    def terms(v):
        return v.items() if isinstance(v, Poly) else [("", Q(v))]

    def __add__(self, v):
        out = Poly(self)
        for k, a in self.terms(v):
            out[k] = out.get(k, 0) + a
            if not out[k]:
                del out[k]
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -a for k, a in self.items()})

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        out = Counter()
        for k, a in self.items():
            for j, b in self.terms(v):
                out["".join(sorted(k + j))] += a * b
        return Poly({k: a for k, a in out.items() if a})

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * Q(1, n)

    def __pow__(self, n):
        return prod([self] * n)


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


# An off-diagonal coordinate represents both symmetric entries.
DIMS = range(3)
PAIRS = [(i, i) for i in DIMS] + list(combinations(DIMS, 2))
SIX = range(6)
WEIGHT = [1, 1, 1, 2, 2, 2]
ID = [1, 1, 1, 0, 0, 0]


def inner(x, y):
    return sum(w * a * b for w, a, b in zip(WEIGHT, x, y))


def apply(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in matrix]


def trace(*ops):
    """Trace of a product of linear maps already in six coordinates."""
    return sum(prod(m[i][j] for m, i, j in zip(ops, path, path[1:] + path[:1]))
               for path in product(SIX, repeat=len(ops)))


def sym_entry(x, i, j):
    return x[PAIRS.index((min(i, j), max(i, j)))]


def jordan_product(v, z):
    def entry(i, j):
        return sum(sym_entry(v, i, k) * sym_entry(z, k, j)
                   + sym_entry(z, i, k) * sym_entry(v, k, j) for k in DIMS) / 2
    return [entry(i, j) for i, j in PAIRS]


def jordan_operator(v):
    def column(k):
        unit = [Q(i == k) for i in SIX]
        raw = jordan_product(v, unit)
        return [z - (ID[k] * a + inner(v, unit) * e) / 3
                for z, a, e in zip(raw, v, ID)]
    return list(zip(*(column(k) for k in SIX)))


def moment_tensor():
    """Solve the six contraction equations for a symmetric four-tensor."""
    m = {}
    for (i, j), tag in zip(combinations(DIMS, 2), "pqr"):
        m[i, i, j, j] = Poly({tag: 1})
    for (i, j), tag in zip(permutations(DIMS, 2), "defghi"):
        m[tuple(sorted((i, i, i, j)))] = Poly({tag: 1})
    for i, j in PAIRS:
        # Exactly one of the three terms is still unknown.
        keys = [tuple(sorted((i, j, k, k))) for k in DIMS]
        unknown, = (k for k in keys if k not in m)
        m[unknown] = 3 * (i == j) - sum(m[k] for k in keys if k in m)
    check(len(m) == 15, "symmetric fourth tensor")
    return [[m[tuple(sorted(i + j))] for j in PAIRS] for i in PAIRS]


def determinant_terms():
    # det([[a,d,e],[d,b,f],[e,f,c]]) = abc+2def-af²-be²-cd².
    terms = Counter()
    for key, val in [("abc", 1), ("def", 2), ("aff", -1), ("bee", -1), ("cdd", -1)]:
        for ijk in permutations("abcdef".index(c) for c in key):
            terms[ijk] += val
    return terms


def contraction(x, y, z):
    terms = determinant_terms()
    return sum(a * b * x[i][p] * y[j][q] * z[k][r]
               for (i, j, k), a in terms.items() for (p, q, r), b in terms.items())


def tensor_audit():
    T = moment_tensor()
    K = [[(T[i][j] - ID[i] * ID[j]) * WEIGHT[j] for j in SIX] for i in SIX]
    a, b, d, e, f, g, s = (Poly({c: 1}) for c in "ABDEFGS")
    B = [b, d, -b-d, e, f, g]
    C = [a*i + v for i, v in zip(ID, B)]
    V = [[v*w for v in C] for w in C]
    x, u = a**2, inner(B, B)
    y = u / 6
    H = apply(K, B)
    U = [z - i*u/3 for z, i in zip(jordan_product(B, B), ID)]
    G = [a*v + 2*w for v, w in zip(B, U)]
    J = jordan_operator(G)
    check(inner(U, U) == u**2/6, "norm U")
    check(apply(J, B) == [a*z + u*v/3 for z, v in zip(U, B)], "Jordan action")
    JB = jordan_operator(B)
    check(trace(K) == Poly({"": 6}), "trace K")
    check(not trace(K, JB), "trace KJ")
    check(trace(K, JB, JB) == u/2 + inner(B, H)/6, "trace KJJ")
    m3 = contraction(T, T, T)/6
    m2 = contraction(T, T, V)/2
    m1 = contraction(T, V, V)/4
    tr2 = trace(K, K)
    check(m3 == 18 - 3*tr2/2 + 2*trace(K, K, K)/3, "third contraction")
    check(m2 == ((18 + tr2/2)*x + (6 - tr2/3)*u - 3*inner(B, H)
                 + 2*inner(H, H) - 2*trace(K, K, J)), "second contraction")
    W = [a*v - w for v, w in zip(B, U)]
    check(m1 == 9*(x-y)**2 + inner(W, apply(K, W)), "first contraction")
    c = Q(9, 8) + 3*s*x/8 - 3*s*y/2
    Y = [[K[i][j] + 3*s*J[i][j]/2 - c*(i == j) for j in SIX] for i in SIX]
    # Cancel the identical terms -s³(det C)² on both sides.
    square = (18 - 18*s*x - 6*s*u + 9*s**2*(x-y)**2 - 4*c**2
              + 3*s*inner(B, H) - 2*s*inner(H, H) + 2*trace(K, Y, Y)/3
              + s**2*(3*x*inner(B, H)/4 - 3*a*inner(U, H) - 3*inner(G, G)/4))
    check(m3 - s*m2 + s**2*m1 == square, "completed square")
    shifted = [[Y[i][j] - s*B[i]*B[j]*WEIGHT[j] for j in SIX] for i in SIX]
    check(trace(K, shifted, shifted) == trace(K, Y, Y)
          - 2*s*inner(H, apply(Y, B)) + s**2*u*inner(B, H), "shifted trace")
    print("Operator square and identities verified symbolically in 16 variables.")


def scalar(x, p, l, n, relaxed):
    """Evaluate directly from the square and the lower bound for tr(KY²)."""
    s, L = Q(11, 12) if relaxed else Q(7, 8), 3*l
    m, N = L*p, L**2 + L*(3-L)*n
    u = m*(1-x)
    y = u/6
    c = Q(9, 8) + 3*s*x/8 - 3*s*y/2
    beta = s*u/2 - c
    # Apply the trace estimate to Y - sigma B ⊗ B. Keep the terms linear
    # in <U,H> and <U,B> separate in Y and Z below.
    sigma = s if relaxed else Q(0)
    det_factor = Q(1, 4) if relaxed else Q(1)
    gamma = beta - sigma*u
    trace_part = (m*(N + 9*s**2*x*y/4 + gamma**2 + 2*gamma*L)
                  + 2*sigma*u*(N + beta*L) - sigma**2*u**2*L)
    h = (18 - 18*s*x - 6*s*u + 9*s**2*(x-y)**2 - det_factor*s**3*(x-y)**3 - 4*c**2
         + s*u*(3*L - 2*N) + 3*s**2*u*(x*L - x - 2*u/3)/4
         + 2*trace_part/3)
    Y, Z = 2*s*(m + sigma*u) - 3*s**2*u, 2*m*s*gamma - 3*s**2*u
    return h, h**2 - x*y*((Y*L + Z)**2 + Y**2*(N - L**2))


GRID = list(product(range(7), repeat=3))


def split(grid, axis):
    left, right = {}, {}
    for pt in GRID:
        if pt[axis]:
            continue
        line = [pt[:axis] + (i,) + pt[axis+1:] for i in range(7)]
        row = [grid[k] for k in line]
        for i in range(7):
            left[line[i]], right[line[6-i]] = row[0], row[-1]
            row = [(a+b)/2 for a, b in zip(row, row[1:])]
    return left, right


def count_boxes(grid, depth=0):
    if min(grid.values()) > 0:
        return 1
    check(depth < 12, "excessive subdivision")

    def score(pair):
        return sum(v <= 0 for sub in pair for v in sub.values())

    children = min((split(grid, a) for a in range(3)), key=score)
    return sum(count_boxes(sub, depth+1) for sub in children)


def scalar_audit(relaxed):
    stem = "Relaxed" if relaxed else "Fourth"
    den = 55296 if relaxed else 4096
    source = Path(__file__).resolve().parents[1] / "lean" / "RA18" / (stem + "Bernstein.lean")
    text = source.read_text(encoding="utf-8")
    arrays = []
    for name in "abcde":
        data = text.split(f"private def {name} : Grid :=")[1].split("private theorem")[0]
        values = list(map(int, re.findall(r"-?\d+", data)))
        check(len(values) == len(GRID), "coefficient count")
        arrays.append(values)
    # The scalar expressions have separate degrees <= 6 in x,p,l. Evaluating
    # all 7^3 rational points determines each polynomial uniquely.
    basis = [[k**i * (6-k)**(6-i) for i in range(7)] for k in range(7)]
    for pt in GRID:
        x, p, l = (Q(i, 6) for i in pt)
        h0, f0 = scalar(x, p, l, Q(0), relaxed)
        h1, f1 = scalar(x, p, l, Q(1), relaxed)
        _, fm = scalar(x, p, l, Q(1, 2), relaxed)
        expected = [h0, h1, f0, 4*fm - f0 - f1, f1]
        weights = [prod(t) for t in product(*(basis[i] for i in pt))]
        for i, array in enumerate(arrays):
            actual = sum(a*b for a, b in zip(weights, array))
            scale = den if i < 2 else den**2
            check(actual == expected[i]*scale*6**18, f"grid {i} at {pt}")
    boxes = []
    for array in arrays:
        grid = {pt: Q(c, prod(comb(6, i) for i in pt)) for pt, c in zip(GRID, array)}
        boxes.append(count_boxes(grid))
    expected_boxes = [3, 1, 6, 5, 2] if relaxed else [2, 2, 8, 7, 11]
    check(boxes == expected_boxes, "subdivision counts")
    print(f"{source.name} verified {len(GRID)*5} root coefficients and {sum(boxes)*len(GRID)} "
          f"positive final coefficients on {boxes} boxes.")


def cyclic_audit():
    """Check the limitation at mass one without using fourth moments."""
    rows = [(2, 1, 0), (2, -1, 0), (0, 2, 1), (0, 2, -1), (1, 0, 2), (-1, 0, 2)]

    def shifted(triple, x):
        # Each unscaled Gram contribution picks up the factor 6/10.
        a, b, c, d, e, f = (Q(3, 5)*sum(v[i]*v[j] for v in triple) - x*(i == j)
                            for i, j in PAIRS)
        return a*b*c + 2*d*e*f - a*f*f - b*e*e - c*d*d

    def average(x):
        return sum(shifted(t, 0)*shifted(t, x) for t in combinations(rows, 3)) / 6**3

    check(average(Q(7, 8)) == Q(824101, 1600000), "cyclic frame at 7/8")
    check(average(1) == Q(-1352, 3125), "cyclic frame at 1")
    print("Cyclic volume average is 824101/1600000 at 7/8 and -1352/3125 at 1.")


def quartic_audit():
    """Expand p(t) = (d-t) F(s-t) with x=4d/3 and compute its two tests."""
    s = Q(7, 8)
    B, D, E, x, t = (Poly({k: 1}) for k in "BDExT")
    d = 3*x/4
    p = (d-t)*(1 + B*(s-t) + D*(s-t)**2 + E*(s-t)**3)

    def test(z):
        return sum((4-key.count("T")) * Poly({key.replace("T", ""): coeff}) * z**key.count("T")
                   for key, coeff in p.items())

    m1 = Poly({key.replace("T", ""): -v for key, v in p.items() if key.count("T") == 3})
    check(test(s) == 4*d - 3*s - s*(s-d)*B, "first test")
    reduced = -B + (5*x-2*s)*D + (15*x*s-3*s**2-d*x)*E
    check(test(x) + 3*x**3*m1/4 == x**2*reduced/4, "second test")
    xmax = Q(11, 12)
    dmax = 3*xmax/4
    check((4*dmax-3*s)/(s*(s-dmax)) == Q(16, 21) < Q(4, 5), "bound on B")
    factor = -1 + (5*xmax-2*s)*Q(4, 15) + (15*xmax*s-3*s**2)*Q(16, 675)
    check(factor < 0, "quartic contradiction")
    print(f"Quartic identities verified with final upper bound ({factor}) B.")


if __name__ == "__main__":
    tensor_audit()
    scalar_audit(False)
    scalar_audit(True)
    cyclic_audit()
    quartic_audit()

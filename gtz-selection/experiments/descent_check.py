"""Exact volume-sampling deletion and independent checks of coefficient descent.

With --select PATH, read {"A": rows, "d": positive_weights} from a JSON file.
Use integers or rational strings, e.g. "3/5". Omitting d uses uniform 1/n.
The output rows S satisfy A_S^T A_S > threshold * A^T diag(d) A in the
positive definite order. Row indices start at zero. The input must have full
column rank r >= 3. The selector enumerates all r-sets, so it is intended
for small inputs. Without arguments, run the exact test collection.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm, prod
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def divide(x, y):
    q, r = divmod(x, y)
    require(r == 0, "nonintegral quotient")
    return q


def det(matrix):
    """Bareiss elimination on an integer square matrix, with det(empty) = 1."""
    a = [list(row) for row in matrix]
    n = len(a)
    last = sign = 1
    for i in range(n - 1):
        if not a[i][i]:
            j = next((j for j in range(i + 1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        top = a[i]
        for j in range(i + 1, n):
            row = a[j]
            for k in range(i + 1, n):
                row[k] = divide(top[i] * row[k] - row[i] * top[k], last)
        last = top[i]
    return sign * a[-1][-1] if a else 1


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def minor(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def gram(a, weights):
    return multiply(zip(*a), [[w*x for x in row] for w, row in zip(weights, a)])


def pencil(a, b, m, n):
    return [[m*x - n*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def rational(x):
    require(type(x) in (int, str), "expected integers or rational strings")
    return Q(x)


def prepare(data):
    a = data["A"]
    n = len(a)
    require(n > 0, "empty frame")
    r = len(a[0])
    require(3 <= r <= n and all(len(row) == r for row in a), "invalid dimensions")
    rows = [[rational(x) for x in row] for row in a]
    scale = lcm(*(x.denominator for row in rows for x in row))
    a = [[int(x*scale) for x in row] for row in rows]
    d = [rational(x) for x in data["d"]] if "d" in data else [Q(1, n)]*n
    require(len(d) == n and min(d) > 0, "weights must be positive and match the rows")
    den = lcm(*(x.denominator for x in d))
    weights = [int(x*den) for x in d]
    # Ignore zero rows before computing the maximum remaining support mass.
    support = [i for i in range(n) if any(a[i])]
    g = gram(a, weights)
    require(det(g) > 0, "frame does not have full column rank")
    b = sum(sorted((d[i] for i in support))[r-3:])
    allowance = Q(43, 49) if r == 3 else Q(11, 4*r) if r < 8 else Q(54, 19*r)
    return a, weights, den, g, b, allowance/b


def basis_data(a, weights, den, g, t):
    """Mass times shifted determinant, omitting det(g)^2 * t.denominator^r."""
    r = len(g)
    records = {}
    for s in combinations(range(len(a)), r):
        rows = [a[i] for i in s]
        volume = det(rows)
        if not volume:
            continue
        mass = volume**2 * prod(weights[i] for i in s)
        h = gram(rows, [1]*r)
        mat = pencil(h, g, den*t.denominator, t.numerator)
        records[s] = mass, mass * det(mat)
    return records


def deletion(a, weights, den, g, t):
    records = basis_data(a, weights, den, g, t)
    r = len(g)
    rows = tuple(range(len(a)))
    terms = {s: value for s, (_, value) in records.items()}
    value = sum(terms.values())
    require(value > 0, "nonpositive initial volume average")
    path = [(rows, value)]
    while len(rows) > r:
        child = dict.fromkeys(rows, value)
        for s, term in terms.items():
            for i in s:
                child[i] -= term
        require(sum(child.values()) == (len(rows)-r)*value, "deletion identity")
        drop = max(rows, key=child.get)
        rows = tuple(i for i in rows if i != drop)
        terms = {s: z for s, z in terms.items() if drop not in s}
        value = child[drop]
        require(value == sum(terms.values()) > 0, "failed deletion")
        path.append((rows, value))
    # Check strict definiteness separately, using Sylvester's criterion.
    h = gram([a[i] for i in rows], [1]*r)
    m = pencil(h, g, den*t.denominator, t.numerator)
    for j in range(1, r+1):
        require(det(minor(m, range(j), range(j))) > 0, "failed selected leading minor")
    return records, path


def select(data):
    a, w, den, g, b, t = prepare(data)
    _, path = deletion(a, w, den, g, t)
    dropped = [next(i for i in u if i not in v)
               for (u, _), (v, _) in zip(path, path[1:])]
    return {"support_budget": str(b), "threshold": str(t),
            "deleted": dropped, "selected": list(path[-1][0])}


def row_kernel(a, weights, g):
    """N = A adj(G) A^T. The row Gram matrix after whitening is den*N/det(G)."""
    r = len(g)
    complement = [tuple(j for j in range(r) if j != i) for i in range(r)]
    adj = [[(-1)**(i+j)*det(minor(g, col, row))
            for j, col in enumerate(complement)] for i, row in enumerate(complement)]
    delta = det(g)
    require(multiply(g, adj) == [[delta*(i == j) for i in range(r)] for j in range(r)],
            "adjugate identity")
    n = multiply(multiply(a, adj), zip(*a))
    check_kernel(n, weights, delta, r)
    return n


def check_kernel(n, weights, delta, rank):
    """Verify weighted projection and trace, also for contracted kernels."""
    nd = [[x*w for x, w in zip(row, weights)] for row in n]
    require(multiply(nd, n) == [[delta*x for x in row] for row in n], "kernel projection")
    require(sum(row[i] for i, row in enumerate(nd)) == rank*delta, "kernel rank")


def gram_minor(n, delta, j):
    return divide(det(minor(n, j, j)), delta**(len(j)-1)) if j else delta


def evaluate(coeff, m, n):
    """Sum_j coeff[j] (-m)^(r-j) n^j in integer arithmetic."""
    return sum(c*(-m)**(len(coeff)-1-j)*n**j for j, c in enumerate(coeff))


def interval(coeff, t):
    """Prove positivity on [0,t] by exact Bernstein coefficients or subdivision."""
    r = len(coeff)-1
    scale = lcm(*(comb(r, i) for i in range(r+1)))
    a = [coeff[r-i] * (-t.numerator)**i * t.denominator**(r-i)
         * (scale//comb(r, i)) for i in range(r+1)]
    controls = [sum(comb(j, i)*a[i] for i in range(j+1)) for j in range(r+1)]

    def positive(row, depth):
        if min(row) > 0:
            return
        require(row[0] > 0 and row[-1] > 0 and depth < 20, "interval certificate failed")
        left, right = [], []
        while row:
            factor = 2**(len(row)-1)
            left.append(row[0]*factor)
            right.append(row[-1]*factor)
            row = [x+y for x, y in zip(row, row[1:])]
        positive(left, depth+1)
        positive(right[::-1], depth+1)

    positive(controls, 0)


def contractions(n, delta, r, w, den, minors, moments):
    """Contract along each nonzero row by an explicit rational Schur complement."""
    ids = range(len(n))
    total = [0]*r
    for i in ids:
        pivot = n[i][i]
        if not pivot:
            require(not any(n[i]), "zero pivot with nonzero row")
            continue
        reduced = [[divide(pivot*x - row[i]*v, delta) for x, v in zip(row, n[i])]
                   for row in n]
        check_kernel(reduced, w, pivot, r-1)
        require(not any(reduced[i]), "pivot row did not vanish")
        other = [j for j in ids if j != i]
        for k in range(r):
            coeff = 0
            for j in combinations(other, k):
                b = gram_minor(reduced, pivot, j)
                require(b == minors[tuple(sorted((*j, i)))], "contraction determinant")
                coeff += prod(w[t] for t in j) * den**k * b*b
            # The factor pivot^2 in the marked row cancels the new denominator.
            total[k] += den*w[i]*coeff
    require(total == [j*moments[j] for j in range(1, r+1)], "differential identity")


def descent(minors, weighted, r, b, moments):
    """Check the cubic and linear descents from all marked subsets."""
    pools = [dict(), dict()]
    for j, value in weighted.items():
        if not value:
            continue
        for h, pool in zip((1, 3), pools):
            size = r-h
            for fixed in combinations(j, size):
                if fixed not in pool:
                    pool[fixed] = [0]*(h+1)
                pool[fixed][len(j)-size] += value
    lo, relaxed, upper = Q(7, 8)/b, Q(11, 12)/b, Q(18, 19)/b
    for h, pool in zip((1, 3), pools):
        count = sum(len(j) == r-h and z > 0 for j, z in minors.items())
        require(len(pool) == count, "missing contraction")
        for c in pool.values():
            # Each polynomial is the contracted profile times a positive constant.
            interval(c, lo)
            if h == 3:
                interval([c[0], 4*c[1], 4*c[2], 4*c[3]], relaxed)
                interval([5*c[0], 6*c[1], 5*c[2], 5*c[3]], upper)
        agg = [sum(row[j] for row in pool.values()) for j in range(h+1)]
        expected = [comb(r-h+j, r-h)*moments[r-h+j] for j in range(h+1)]
        require(agg == expected, "marked subset sum")
        if h == 1:
            require(agg == [moments[r-1], r*moments[r]], "linear transfer")
        else:
            factor = r*(r-1)*(r-2)
            require([6*c for c in agg] ==
                    [6*moments[r-3], 6*(r-2)*moments[r-2],
                     3*(r-1)*(r-2)*moments[r-1], factor*moments[r]],
                    "normalized cubic derivative")


def audit(name, data):
    a, w, den, g, b, t = prepare(data)
    records, path = deletion(a, w, den, g, t)
    r = len(g)
    ids = range(len(a))
    delta = det(g)
    kernel = row_kernel(a, w, g)
    # Use D(J) = det(G) det(A_J G^(-1) A_J^T). Then b_J in the
    # manuscript is den^|J| D(J) / det(G), and all entries here are integers.
    minors = {}
    weighted = {}
    moments = [0]*(r+1)
    for k in range(r+1):
        for j in combinations(ids, k):
            z = gram_minor(kernel, delta, j)
            require(z >= 0, "negative Gram minor")
            minors[j] = z
            weighted[j] = den**k * prod(w[i] for i in j) * z*z
            moments[k] += weighted[j]
    require(moments[0] == delta**2, "empty minor")
    require(sum(v for v, _ in records.values()) == delta, "total probability")
    fields = [(-1)**i * (2*i+1) for i in ids]
    lhs = sum(v * prod(fields[i] for i in s) for s, (v, _) in records.items())
    require(lhs == det(gram(a, [w[i]*fields[i] for i in ids])), "external-field expansion")

    inclusion = dict.fromkeys(minors, 0)
    coefficients = {}
    for s in combinations(ids, r):
        rows = [a[i] for i in s]
        h = gram(rows, [1]*r)
        mass, term = records.get(s, (0, 0))
        require(mass == prod(w[i] for i in s)*minors[s], "square Gram identity")
        coeff = []
        for k in range(r+1):
            subtotal = 0
            for j in combinations(s, k):
                inclusion[j] += mass
                subtotal += minors[j]
            coeff.append(den**k * subtotal)
        # r+1 different values identify this degree-r determinant polynomial.
        for z in range(-r, 1):
            require(evaluate(coeff, z, 1) == det(pencil(h, g, den, z)),
                    "individual characteristic expansion")
        if mass:
            require(mass*evaluate(coeff, t.numerator, t.denominator) == term,
                    "endpoint determinant")
            coefficients[s] = [mass*c for c in coeff]
    for j, v in inclusion.items():
        require(v == prod(w[i] for i in j)*minors[j], "inclusion marginal")

    for rows, score in path:
        support = set(rows)
        c = [0]*(r+1)
        for s, entries in coefficients.items():
            if support.issuperset(s):
                c = [x+y for x, y in zip(c, entries)]
        if len(rows) == len(a):
            require(c == moments, "averaged characteristic polynomial")
        require(evaluate(c, t.numerator, t.denominator) == score, "restricted average")
        interval(c, t)

    contractions(kernel, delta, r, w, den, minors, moments)
    descent(minors, weighted, r, b, moments)
    print(f"{name} rows={len(a)} rank={r} sets={comb(len(a), r)} bases={len(records)} "
          f"marginals={len(inclusion)} threshold={t} selected={path[-1][0]}")


def examples():
    folder = Path(__file__).resolve().parents[1] / "certificates"
    paths = sorted(folder.glob("*.json"))
    require(paths, "no stored examples")
    for file in paths:
        yield file.stem, json.loads(file.read_text(encoding="utf-8"))
    # The six-row cyclic example has a negative volume average at mass one.
    yield "cyclic", {"A": [[2, 1, 0], [2, -1, 0], [0, 2, 1], [0, 2, -1],
                           [1, 0, 2], [-1, 0, 2]]}
    # A zero row, dependent rows, unequal weights and rational entries.
    yield "weighted", {"A": [[1, 0, 2, 0], [0, 2, 0, "3/7"], [1, 1, 1, -1],
                             [0, 2, 1, 1], [2, -1, 0, 0], [0, 0, 0, 0],
                             [2, 0, 4, 0], [0, 3, 1, -1]],
                       "d": ["1/5", "2/7", "3/8", "1/2", "1/3", 4, "1/3", "1/9"]}
    # The lower Vandermonde powers keep all square bases nonsingular.
    yield "dense", {"A": [[i**j for j in range(9)] for i in range(1, 13)],
                    "d": [str(Q(i, 78)) for i in range(1, 13)]}
    # Both rank and corank reach eight. Parallel copies give many zero determinants.
    unit = [[int(i == j) for j in range(8)] for i in range(8)]
    yield "balanced", {"A": unit + [[1]*8] + unit[:7]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--select", type=Path, help="select a basis from a rational JSON input")
    args = parser.parse_args()
    if args.select:
        print(json.dumps(select(json.loads(args.select.read_text(encoding="utf-8")))))
    else:
        for name, data in examples():
            audit(name, data)


if __name__ == "__main__":
    main()

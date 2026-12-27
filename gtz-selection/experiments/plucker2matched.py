"""Replay positive polynomial identities for three matched doubles.

Only standard-library integers and nonnegative polynomials are used.
The independent search program uses numerical linear programming.
"""

from ast import literal_eval
from collections import Counter
from itertools import combinations_with_replacement, permutations
from pathlib import Path


def require(pred, reason):
    if not pred:
        raise ArithmeticError(reason)


def forms(mode, x, y):
    """Return four times the seven homogenized tests, in order X, then ik."""
    z, u = sum(x), sum(y)
    p = [z - a for a in x[1:4]]
    w = x[4:]
    q = [a - b for a, b in zip(p, w)]
    b = [2 * u - mode * y[0] - 2 * a for a in y[1:]]
    lam = 2 * z * u + sum(a * c for a, c in zip(q, b))
    gap = 4 * (sum(b) - 2 * u) * sum(a * c * d for a, c, d in zip(p, w, b))
    tests = [gap - (lam - 2 * sum(a * c for a, c in zip(p, b))) ** 2]
    for j in range(3):
        for i in ((j + 1) % 3, (j + 2) % 3):
            k = 3 - i - j
            v = w[i] * q[i] * b[i] + p[j] * w[j] * b[j] - p[k] * q[k] * b[k]
            tests.append(4 * (2 * u - b[j]) * v +
                         (lam - 2 * q[i] * b[i] - 2 * p[j] * b[j]) ** 2)
    return tests


def inputs(n, order, split=()):
    """Sorted coordinates from successive nonnegative differences."""
    for i in range(n):
        v = [int(j == i) for j in range(n)]
        if split:
            a, b = split
            v[a] += v[b]
        for j in range(len(order) - 1, 0, -1):
            v[order[j - 1]] += v[order[j]]
        yield v


def polarize(vectors, evaluate):
    """Apply quadratic polarization to a vector of outputs."""
    diag = [evaluate(v) for v in vectors]
    for i, j in combinations_with_replacement(range(len(vectors)), 2):
        if i == j:
            yield (i, j), diag[i]
        else:
            total = evaluate([x + y for x, y in zip(vectors[i], vectors[j])])
            yield (i, j), [t - a - b for t, a, b in zip(total, diag[i], diag[j])]


def polynomials(mode, order, split):
    X = list(inputs(7, order))
    Y = list(inputs(4, (1, 2, 3), split))
    out = [[] for _ in range(7)]

    def evaluate(x):
        return [k for _, row in polarize(Y, lambda y: forms(mode, x, y)) for k in row]

    for a, row in polarize(X, evaluate):
        for j, b in enumerate(combinations_with_replacement(range(4), 2)):
            for k, c in enumerate(row[7*j:7*j+7]):
                if c:
                    out[k].append((a, b, c))
    return out


def check(mode, order, split, terms):
    require(terms, "empty multiplier list")
    tests = polynomials(mode, order, split)
    out = Counter()
    deg = None
    for (a, b, k), coeff in terms.items():
        require(type(coeff) is int and coeff > 0, "multiplier sign")
        require(type(k) is int and 0 <= k < 7, "index")
        for group, n in ((a, 7), (b, 4)):
            require(all(type(i) is int and 0 <= i < n for i in group), "monomial index")
        if deg is None:
            deg = len(a) + 2, len(b) + 2
        require(deg == (len(a)+2, len(b)+2), "bidegree")
        for i, j, value in tests[k]:
            key = tuple(sorted(a + i)), tuple(sorted(b + j))
            out[key] += coeff * value
    require(max(out.values()) <= 0, "positive coefficient")
    for i in range(4):
        require(out[(0,) * deg[0], (i,) * deg[1]] < 0, "missing strict coefficient")
    return deg


def charts():
    for mode in (0, 1):
        for order in permutations(range(1, 7)):
            if order[0] <= 3:
                yield mode, order


def main():
    archive = {}
    path = Path(__file__).with_name("plucker2matched.txt")
    for line in path.read_text().splitlines():
        mode, order, split, terms = literal_eval(line)
        key = mode, order, split
        require(key not in archive, "duplicate chart")
        archive[key] = terms
    counts = Counter()
    for mode, order in charts():
        splits = [()] if (mode, order, ()) in archive else [(0, 1), (1, 0)]
        for split in splits:
            terms = archive.pop((mode, order, split))
            counts[check(mode, order, split, terms)] += 1
    require(not archive, "unexpected chart")
    print("720 ordered domains,", sum(counts.values()), "certified pieces", dict(counts))
    print("No failure with a rank-one contact and three matched doubles.")


if __name__ == "__main__":
    main()

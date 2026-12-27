"""Independent reconstruction of the two Laurent polynomials and both
directional derivatives in each of the final rank-one slope certificates.

The input charts and the expressions under test are taken from the verifier.
Rebuild the alternating cycles directly here. All angular steps divide pi/12.
Use x^8 = x^4 - 1 for the primitive 24th root x. Exponents are sparse
integers, with phase stored modulo 24 only at the end of a multiplication.
There is no numerical evaluation or polynomial interpolation.
"""

import sys
from ast import literal_eval
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import plucker2tenlast as verifier


def check(b):
    if not b:
        raise ArithmeticError("inconsistent Fourier expansion")


# Kronecker substitution. There are at most 12 factors per monomial.
# Control all three frequency sums and the phase coordinate separately.
B = 4096


def key(freq, phase):
    check(all(12 * abs(x) < B // 2 for x in freq) and 0 <= phase < 24)
    a, b, c = freq
    return ((a * B + b) * B + c) * B + phase


def reduced(poly):
    out = defaultdict(int)
    for k, c in poly.items():
        h, t = divmod(k, B)
        check(t < 48)
        q, r = divmod(t, 12)
        if q % 2:
            c = -c
        if r >= 8:
            out[h * B + r - 4] += c
            out[h * B + r - 8] -= c
        else:
            out[h * B + r] += c
    return {k: c for k, c in out.items() if c}


def add(*terms):
    u = defaultdict(int)
    for a, d in terms:
        for j, b in d.items():
            u[j] += a * b
    return reduced(u)


def mul(p, q):
    out = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            out[i + j] += a * b
    return reduced(out)


def lin(*terms):
    return tuple(add(*[(a, k[i]) for a, k in terms]) for i in (0, 1))


def times(X, Y):
    return mul(X[0], Y[0]), add((1, mul(X[0], Y[1])), (1, mul(X[1], Y[0])))


def phases(row, velocity, n, edge):
    value, derivative = defaultdict(int), defaultdict(int)
    for s in (-1, 1):
        v = [s * 6 * x for x in row]
        check(all(x.denominator == 1 for x in v))
        a, b, c, t = map(int, v)
        p = (t + 6 * s) % 24
        value[key((a, b, c), p)] += 1
        derivative[key((a, b, c), (p + 6) % 24)] += s * (n // 2) * velocity
        derivative[key((a, b, c), p)] += edge
    return reduced(value), reduced(derivative)


def alternating(G, omit):
    # Enumerate directed cycles with a fixed first label, then halve.
    labels = [j for j in range(6) if j != omit]
    terms = []
    for tail in permutations(labels[1:]):
        seq = (labels[0],) + tail
        cycle = seq if omit is None else (omit,) + seq
        sign = (-1) ** sum(i > j for i, j in combinations(cycle, 2))
        jet = ({0: 1}, {})
        for i, j in zip(seq, seq[1:] + seq[:1]):
            jet = times(jet, G[min(i, j), max(i, j)])
        terms.append(((-2 if omit is None else 8) * sign, jet))
    return lin(*terms)


def reconstruct(A, u, edge, n):
    G = {
        p: phases(r, v, n, edge if p == (0, 1) else 0)
        for p, r, v in zip(combinations(range(6), 2), A, u)
    }
    X = [alternating(G, i) for i in range(6)]
    H = alternating(G, None)
    S = lin(*[(1, t) for t in X])
    R = lin(*[(1, times(X[j], times(G[0, j], G[0, j]))) for j in range(1, 6)])
    square = times(S, S)
    return lin((16, times(H, H)), (4, times(X[0], R)), (-1, square)), square


def convert(f, n):
    k = 12 // n
    return reduced(
        {key((a * k, b * k, c * k), d * k): y for (a, b, c, d), y in f.items()}
    )


def leaves(t):
    if t[0] == "tree":
        for j in t[1:]:
            yield from leaves(j)
    elif t[0] == "split":
        yield from leaves(t[2])
        yield from leaves(t[3])
    elif t[0] in ("small", "smalldis", "slope", "slopedis"):
        yield t[3], t[4]


def main():
    tests = [
        literal_eval(s)
        for s in Path(__file__)
        .with_name("plucker2tenlast.txt")
        .read_text()
        .splitlines()
    ]
    count = 0
    for case, test in zip(verifier.catalog(), tests, strict=True):
        A = case[3]
        n = 2 * lcm(*(Fraction(x).denominator for row in A for x in row))
        check(12 % n == 0)
        for u, edge in leaves(test):
            expected = verifier.derivative(A, u, edge, n)
            actual = reconstruct(A, u, edge, n)
            for i in range(2):
                for j in range(2):
                    check(actual[i][j] == convert(expected[i][j], n))
            count += 1
    check(count == 63)
    print(
        "Independent cycle reconstruction",
        count,
        "directions and",
        4 * count,
        "polynomial checks",
    )


if __name__ == "__main__":
    main()

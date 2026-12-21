"""Degree-five and degree-six tests for the diagonal direction scheme.

Run from symplectic-ed with python3 code/check_cone_ranks.py. All entries are
exact. The 96 isolated residue directions are read from diagonal96.json and
checked by the existing check_diagonal96.py. This script computes the ranks
and the transverse conic data separately. No affine solution count is made.
"""

from collections import defaultdict
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import platform
import resource
import time

import flint
from flint import nmod_mat as Mat

import check_diagonal96 as isolated

PRIME = 1009
DATA = (1, 5, 12, 70, 23, 68, 83, 37)
N = 24
DEGREES = (3, 4, 5, 6)
QUOTIENT = {2: 205, 3: 573, 4: 326, 5: 360, 6: 408}
K = flint.fq_default_ctx(
    modulus=flint.fmpz_mod_poly_ctx(PRIME)([11, -1, 1]), var="z"
)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def coordinates():
    """The two linear tests, paired zeros and a character basis of the kernel."""
    d, j = Mat(8, 8, PRIME), Mat(8, 8, PRIME)
    for i in range(8):
        d[i, i] = DATA[i]
        j[i, (i + 4) % 8] = 1 if i < 4 else -1

    def linear(x):
        rows = [x[i, k] for i in range(8) for k in (i, (i + 4) % 8)]
        for y in (x, x.transpose()):
            a = d * y - y.transpose() * d
            rows.extend((j * a + a * j).entries())
        return rows

    tests = []
    for i, k in product(range(8), repeat=2):
        x = Mat(8, 8, PRIME)
        x[i, k] = 1
        tests.append(linear(x))
    require(Mat(tests, PRIME).rank() == 64 - N, "wrong linear rank")
    basis, weights, picks = [], [], []
    for i, k in combinations(range(4), 2):
        for flip, sign in product((0, 1), (1, -1)):
            a, b = k + 4 * flip, k + 4 * (1 - flip)
            x = (1 - 2 * flip) * (DATA[b] - sign * DATA[i + 4])
            y = sign * DATA[i] - DATA[a]
            z = Mat(8, 8, PRIME)
            z[i, a], z[a, i] = x, sign * x
            z[i + 4, b], z[b, i + 4] = y, sign * y
            require(not any(linear(z)), "invalid linear basis")
            require(x % PRIME != 0, "coordinate formula denominator")
            picks.append((i, a, sign, x))
            basis.append(z)
            weights.append((1 << i) ^ (1 << k) ^ (flip << 4) ^ ((sign < 0) << 5))
    require(Mat([z.entries() for z in basis], PRIME).rank() == N, "kernel basis")
    print("Linear rank 40, coordinates 24")
    return j, basis, weights, picks


def square(j, x):
    entries = []
    for y in (x, x.transpose()):
        b = y.transpose() * y * j
        entries.extend((y.transpose() * j * y - b - b.transpose()).entries())
    return entries


def reduced_columns(matrix, slots, color, previous, active):
    """Free columns and the residue class of each slot in this block."""
    echelon, rank = matrix.rref()
    pivot = {}
    col = 0
    for row in range(rank):
        while not echelon[row, col]:
            col += 1
        pivot[col] = row
        col += 1
    free, results = {}, {}
    for col, (i, t) in enumerate(slots):
        if col not in pivot:
            free[col] = len(active)
            active.append((color, (i,) + previous[t][1]))
            results[i, t] = [(free[col], 1)]
    for col, row in pivot.items():
        results[slots[col]] = [
            (idx, -int(echelon[row, pos]))
            for pos, idx in free.items() if echelon[row, pos]
        ]
    return results


def initial(j, basis, variables):
    colors = [v[0] for v in variables]
    pairs = list(combinations_with_replacement(range(N), 2))
    squares = [square(j, z) for z in basis]
    polys = []
    slots = defaultdict(list)
    for i, k in pairs:
        slots[colors[i] ^ colors[k]].append((i, k))
        if i == k:
            polys.append(squares[i])
        else:
            values = square(j, basis[i] + basis[k])
            polys.append([a - b - c for a, b, c in zip(values, squares[i], squares[k])])
    # Splitting the rows by characters could enlarge their span. Compare ranks.
    rank = Mat(polys, PRIME).rank()
    active, maps = [], {}
    for color, block in slots.items():
        mat = Mat([polys[pairs.index(pair)] for pair in block], PRIME).transpose()
        maps.update(reduced_columns(mat, block, color, variables, active))
    require(len(active) == len(pairs) - rank == QUOTIENT[2], "graded quadratic span")
    for i, k in pairs:
        maps[k, i] = maps[i, k]
    print("Quadratic rank", rank, "quotient", len(active))
    return active, maps


def advance(variables, previous, current, maps):
    """Present V times the preceding quotient and factor out commutations."""
    slots, rows = defaultdict(list), defaultdict(list)
    indices = {}
    for i, (a, _) in enumerate(variables):
        for k, (b, _) in enumerate(current):
            indices[i, k] = len(slots[a ^ b])
            slots[a ^ b].append((i, k))
        for l in range(i):
            for t, (b, _) in enumerate(previous):
                rows[a ^ variables[l][0] ^ b].append((i, l, t))
    active, new_maps = [], {}
    for color, block in slots.items():
        mat = Mat(len(rows[color]), len(block), PRIME)
        for r, (i, l, t) in enumerate(rows[color]):
            for k, value in maps[l, t]:
                mat[r, indices[i, k]] = value
            for k, value in maps[i, t]:
                mat[r, indices[l, k]] = -value
        new_maps.update(reduced_columns(mat, block, color, current, active))
    return active, new_maps


def monomials(j, basis, weights):
    variables = [(a, (i,)) for i, a in enumerate(weights)]
    previous = variables
    current, maps = initial(j, basis, variables)
    result = {}
    for degree in DEGREES:
        new, maps = advance(variables, previous, current, maps)
        previous, current = current, new
        require(len(current) == QUOTIENT[degree], "homogeneous rank")
        result[degree] = [word for _, word in current]
        print("Degree", degree, "quotient", len(current), flush=True)
    return result


def root(x):
    y = x.sqrt()
    require(y * y == x, "invalid square root")
    return min((y, -y), key=lambda a: a.to_list())


def coordinate_vector(x, basis, picks):
    z = [(x[i][k] + s * x[k][i]) / (2 * h) for i, k, s, h in picks]
    for i, k in product(range(8), repeat=2):
        require(x[i][k] == sum(
            (a * int(b[i, k]) for a, b in zip(z, basis) if b[i, k]), K(0)
        ), "direction outside linear chart")
    return z


def conic_jets(basis, picks):
    p = [(K(DATA[i]) + DATA[i + 4]) / 2 for i in range(4)]
    q = [(K(DATA[i]) - DATA[i + 4]) / 2 for i in range(4)]
    g = [x * y for x, y in zip(p, q)]
    r = [1 / root(x) for x in g]
    imaginary = K(469)
    require(imaginary * imaginary == K(-1), "square root of minus one")
    for e, sign, transpose in product((imaginary, -imaginary), (1, -1), (False, True)):
        for t in range(13):
            x, y, z = K(1 - t*t), imaginary * (1 + t*t), K(2*t)
            blade = [[0, x, y, z], [-x, 0, sign*z, -sign*y],
                     [-y, -sign*z, 0, sign*x], [-z, sign*y, -sign*x, 0]]
            h = [[r[i]*v*r[k] for k, v in enumerate(row)] for i, row in enumerate(blade)]

            def entry(i, j, slot):
                a, b = i % 4, j % 4
                left, opposite = (1, 1) if i < 4 else (e, -e)
                right, other = (1, 1) if j < 4 else (e, -e)
                if slot == 0:
                    return left*h[a][b]*(p[b]*right - q[b]*other)
                if slot == 1:
                    return (-left*p[a]**2 + opposite*g[a])*h[a][b]*p[b]*right
                return (-left*q[a]**2 + opposite*g[a])*h[a][b]*q[b]*other

            def vector(slot):
                w = [[entry(i, j, slot) for j in range(8)] for i in range(8)]
                return coordinate_vector(list(zip(*w)) if transpose else w, basis, picks)

            yield t, vector(0), vector(1), vector(2)


def isolate_points(data, basis, picks):
    for a, b, *cs in data["pairs"]:
        t = root(K(b*b - 4*a))
        for z in ((t-b)/2, (-t-b)/2):
            require(z*z + b*z + a == 0, "residue modulus")
            w = [cs[i] + z * cs[i+1] for i in range(0, 128, 2)]
            yield coordinate_vector([w[i:i+8] for i in range(0, 64, 8)], basis, picks)


def verify_jet(j, basis, point, tangent):
    # Directly test the original homogeneous equations at a point or its
    # first variation. No multiplication table enters this check.
    def dense(v):
        return Mat([[int(t) for t in a.to_list()] for a in v], PRIME).transpose()

    B = Mat([x.entries() for x in basis], PRIME)

    def pair(v):
        a, b = (dense(v) * B).table()
        return Mat(8, 8, a, PRIME), Mat(8, 8, b, PRIME)

    def mul(x, y):
        a, b = x
        c, d = y
        return a*c - 11*(b*d), a*d + b*c + b*d

    def tr(x):
        return x[0].transpose(), x[1].transpose()

    u = pair(point)
    v = u if tangent is None else pair(tangent)
    for x, y in ((u, v), (tr(u), tr(v))):
        for form in (j, identity()):
            a = mul(tr(x), (form*y[0], form*y[1]))
            b = mul(tr(y), (form*x[0], form*x[1]))
            require(all(not any((l + r).entries()) for l, r in zip(a, b)),
                    "polarization of the alternating or ordinary Gram matrix")


def identity():
    return Mat([[int(i == j) for j in range(8)] for i in range(8)], PRIME)


def evaluate(words, point, tangent=None):
    result = []
    for word in words:
        a, b = K(1), K(0)
        for i in word:
            if tangent is not None:
                b = b * point[i] + a * tangent[i]
            a *= point[i]
        result.append((a if tangent is None else b).to_list())
    return result


def rank(rows):
    # Restrict scalars using z^2=z-11, rather than counting real and
    # imaginary parts of each row as separate functionals over the extension.
    table = []
    for row in rows:
        table.append([r for x, y in row for r in (int(x), -11*int(y))])
        table.append([r for x, y in row for r in (int(y), int(x)+int(y))])
    value = Mat(table, PRIME).rank()
    require(value % 2 == 0, "extension rank")
    return value // 2


def run():
    print(platform.platform(), "Python", platform.python_version(), "python-flint", flint.__version__)
    print("Exact arithmetic over", K, "deterministic, no seed")
    print("Diagonal", DATA)
    require(tuple(isolated.d) == DATA and isolated.p == PRIME, "isolated input mismatch")
    payload = Path(__file__).with_name("diagonal96.json").read_bytes()
    print("diagonal96.json SHA-256", sha256(payload).hexdigest())
    data = json.loads(payload)
    isolated.verify(data)
    j, basis, weights, picks = coordinates()
    words = monomials(j, basis, weights)
    rows = {d: [] for d in DEGREES}
    for t, point, first, second in conic_jets(basis, picks):
        for tangent in (None, first, second):
            verify_jet(j, basis, point, tangent)
            for degree in DEGREES:
                if t <= 2*degree:
                    rows[degree].append(evaluate(words[degree], point, tangent))
    extra = list(isolate_points(data, basis, picks))
    require(len(extra) == 96, "isolated evaluations")
    for point in extra:
        verify_jet(j, basis, point, None)
    for degree in DEGREES:
        r = rank(rows[degree])
        s = rank(rows[degree] + [evaluate(words[degree], a) for a in extra])
        require(r == 24*(2*degree + 1) and s == r + 96, "evaluation rank")
        if degree >= 5:
            require(s == QUOTIENT[degree], "duals do not span")
        print("Degree", degree, "conic jets", r, "with 96 lines", s)
    print("Graded tests passed. No affine root count is asserted.")


if __name__ == "__main__":
    start = time.monotonic()
    run()
    print("Elapsed seconds", time.monotonic() - start, "maxrss",
          "(Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

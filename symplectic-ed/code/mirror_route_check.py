"""Independent exact lower-bound checker for the mirror-fixed residue packets.

Only the JSON, Python and python-flint are needed. Matrix residuals and the
full ambient Jacobian use the original matrix entries, without orbit slicing.
"""
from collections import Counter
import json
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import nmod_poly

P = 1009
D = [1, 5, 12, 70, 23, 68, 83, 37]
FILE = Path(__file__).resolve().parent/"mirror_route_packets.json"


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def poly(items):
    return nmod_poly(items, P)


def s(i):
    return 1 if i < 4 else -1


def zero():
    return [[poly([]) for _ in D] for _ in D]


def unpack(m, active, y):
    """Return X as well as one nonzero-scaled linear form for every free coordinate."""
    x = zero()
    k = 0
    for i in active:
        x[i][i] = y[k]
        k += 1
    edges = []
    for i in range(m):
        for j in range(i+1, m):
            for t in (1, -1):
                u = D[j+4]-t*D[i+4]
                v = t*D[i]-D[j]
                require(u % P != 0, "non-injective coordinates")
                x[i][j] += u*y[k]
                x[j][i] += t*u*y[k]
                x[i+4][j+4] += v*y[k]
                x[j+4][i+4] += t*v*y[k]
                # Sign changes and transpose jointly act diagonally on these
                # parameters. Their support detects orbit size.
                edges.append((y[k], (1 << i) ^ (1 << j) ^ (int(t < 0) << 5)))
                k += 1
    require(k == len(y), "number of coordinates")
    return x, edges


def residual(active, x, f):
    def normal(i, j):
        r = j ^ 4
        return s(r)*(D[i]*x[i][r]-sum(x[k][i]*x[k][r] for k in active)) % f

    for i in active:
        for j in active:
            require(i//4 == j//4 or not x[i][j], "mirror")
            a = sum(s(k)*x[k][i]*x[k ^ 4][j] for k in active)
            require(a % f == poly([s(i)*int((i ^ 4) == j)]), "symplectic")
            require(normal(i, j)+normal(j, i) == 0, "critical")


def jacobian(active, x):
    """Each column is the derivative at X in a single matrix unit E_uv."""
    for v in active:
        for u in active:
            # A = X^t J E_uv, B = ((D-X)^t E_uv - E_uv^t X)J
            a, b = zero(), zero()
            for t in active:
                a[t][v] = x[u ^ 4][t]*s(u ^ 4)
                b[v][t ^ 4] -= x[u][t]*s(t)
                b[t][v ^ 4] += (D[u]*int(t == u)-x[u][t])*s(v)
            yield [a[i][j]-a[j][i]+b[i][j]+b[j][i] for i in active for j in active]


def nonsingular(columns, f):
    """Eliminate a unit pivot or split the square-free modulus by a gcd."""
    while columns and f.degree():
        first = columns[0]
        for i, v in enumerate(first):
            h, inv, _ = v.xgcd(f)
            if h.degree() == f.degree():
                continue
            if h.degree():
                nonsingular([[q % h for q in row] for row in columns], h)
                f = f // h
                h, inv, _ = v.xgcd(f)
            require(h.is_one(), "pivot")
            scale = [(u*inv) % f for u in first]
            columns = [[(r[j]-scale[j]*r[i]) % f for j in range(len(r)) if j != i]
                       for r in columns[1:]]
            break
        else:
            raise ArithmeticError("Jacobian has a zero column")


def support(f, edges):
    """Count by the order of the character subgroup on the nonzero entries."""
    blocks = [({0}, f)]
    for entry, tag in edges:
        new = []
        for group, g in blocks:
            h = g.gcd(entry)
            if h.degree():
                new.append((group, h))
            if h.degree() < g.degree():
                new.append((group | {x ^ tag for x in group}, g // h))
        blocks = new
    count = Counter()
    for group, g in blocks:
        count[len(group)] += g.degree()
    return count


def check(m, records):
    active = [i for i in range(8) if i % 4 < m]
    previous = []
    count = Counter()
    for data in records:
        f = poly(data["polynomial"])
        y = [poly(t) for t in data["coordinates"]]
        lam = data["projection"]
        require(f.degree() > 0 and f.gcd(f.derivative()).is_one(), "square-free")
        require(all(z.degree() < f.degree() for z in y), "degree")
        require(len(y) == len(lam), "projection size")

        def project(a):
            return sum(c*b for c, b in zip(a, y)) % f

        require(project(lam) == poly([0, 1]) % f, "internal separation")
        for a, b in previous:
            require(f.gcd(b.compose_mod(project(a), f)).is_one(), "packet separation")
        previous.append((lam, f))
        x, edges = unpack(m, active, y)
        residual(active, x, f)
        nonsingular(list(jacobian(active, x)), f)
        count.update(support(f, edges))
        print("rank", m, "certified distinct nonsingular points", f.degree(),
              "ambient Jacobian size", len(active)**2)
    total = sum(count.values())
    require(total == [4, 20, 176, 2544][m-1], "packet count")
    expected = [{1: 4}, {1: 16, 2: 4}, {1: 64, 2: 48, 4: 64},
                {1: 256, 2: 384, 4: 1072, 8: 512, 16: 320}]
    require(dict(count) == expected[m-1], "orbit profile")
    print("rank", m, "total", total, "by character group order", dict(sorted(count.items())),
          "weighted sum", sum(k*v for k, v in count.items()))


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__,
          "exact arithmetic, no random choices")
    doc = json.loads(FILE.read_text())
    require(doc["p"] == P and doc["diagonal"] == D and len(doc["ranks"]) == 4, "input")
    print("prime", P, "paired prefixes of", D)
    for m, records in enumerate(doc["ranks"], 1):
        check(m, records)
    print("all lower bounds verified, upper bounds require the spanning calculation")
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

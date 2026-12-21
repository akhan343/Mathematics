"""Independent verifier for planes.json. Python integers, no numerical libraries.

Field entries are a+103*b, representing a+i*b over F_103. Evaluate the
Frechet derivative directly, without finite differences or linear solves.
"""
import hashlib
import json
from pathlib import Path
import resource
import sys
import time

P = 103
DATA = ([32, 13, 6, 34], [34, 49, 37, 8, 48, 39])


def require(ok, name):
    if not ok:
        raise ValueError(name)


def elt(c):
    require(type(c) is list and len(c) == 2 and
            all(type(z) is int and 0 <= z < P for z in c), "field entry")
    return c[0] + P*c[1]


def add(*xs):
    return sum(x % P for x in xs) % P + P*(sum(x // P for x in xs) % P)


def neg(x):
    return (-x) % P + P*(-(x // P) % P)


def mul(x, y):
    b, a = divmod(x, P)
    d, c = divmod(y, P)
    return (a*c - b*d) % P + P*((a*d + b*c) % P)


def transpose(a):
    return list(zip(*a))


def dot(a, b):
    return add(*map(mul, a, b))


def mat(a, b):
    columns = transpose(b)
    return [[dot(u, v) for v in columns] for u in a]


def turn(a):
    k = len(a)//2
    return a[k:] + [[neg(x), neg(y)] for x, y in a[:k]]


def gram(a, b):
    x, y = transpose(a)
    u, v = transpose(b)
    return [dot(x, u), dot(y, v), dot(x, v), dot(x, transpose(turn(b))[1])]


def part(a, q):
    u, v, h, s = q
    return [[add(mul(x, u), mul(y, h), neg(mul(t, s))),
             add(mul(x, h), mul(y, v), mul(r, s))]
            for (x, y), (r, t) in zip(a, turn(a))]


def split(x, k):
    rows = [x[j:j+2] for j in range(8, len(x), 2)]
    return x[:4], x[4:8], rows[:2*k], rows[2*k:]


def first(a, q, da=None):
    g = gram(a, a if da is None else da)
    if da is not None:
        g = list(map(add, g, gram(da, a)))
    return [add(z, neg(q[i])) if i < 3 else z for i, z in enumerate(g)]


def check_point(d, record):
    n, k = 8 + 4*len(d), len(d)//2
    require(len(record["point"]) == n and len(record["inverse"]) == n*n, "shape")
    p, q, a, b = split(list(map(elt, record["point"])), k)
    for u, v, h, s in (p, q):
        require(h == 0 and mul(u, v) not in (0, mul(s, s)), "inactive determinant")
    z = mat(a, transpose(b))
    require(all(any(z[j]) or any(z[j+k]) for j in range(k)), "row support")
    require(mat(transpose(a), a) == [[1, 0], [0, 1]], "normalization")
    require(not any(first(a, q) + first(b, p)), "frame constraints")
    # E=A at the base point. The gauge term vanishes in the value.
    for left, right, data in ((part(a, p), b, d), (part(b, q), a, d)):
        for row, source, delta in zip(left, right, data):
            require(row == [mul(delta, v) for v in source], "frame residual")
    inverse = list(map(elt, record["inverse"]))
    for i in range(n):
        dp, dq, c, f = split(inverse[i*n:(i+1)*n], k)
        # E remains fixed when taking the derivative.
        guard = mat(a, mat(transpose(a), c))
        image = first(b, dp, f) + first(a, dq, c)
        for t, u, v, g in ((part(c, p), part(a, dp), f, guard),
                            (part(f, q), part(b, dq), c, [[0, 0]]*len(d))):
            image.extend(add(t[j][l], u[j][l], neg(mul(d[j], v[j][l])), g[j][l])
                         for j in range(len(d)) for l in range(2))
        require(image == [int(j == i) for j in range(n)], "Jacobian preimage")
    return tuple(map(tuple, z)), p[0] == p[1]


def verify(doc):
    require(doc["prime"] == P and len(doc["tables"]) == 2, "header")
    for table, d, count in zip(doc["tables"], DATA, [12, 80]):
        require(table["d"] == d and len(table["points"]) == count, "table")
        points = [check_point(d, record) for record in table["points"]]
        require(len({z for z, _ in points}) == count, "separation")
        print("pairs", len(d)//2, "datum", d, "distinct simple modular witnesses",
              count, "scalar K in residue field", sum(t for _, t in points),
              "preimages", count*(8+4*len(d)))


def main():
    start = time.monotonic()
    path = Path(__file__).resolve().parents[1]/"certificates"/"planes.json"
    raw = path.read_bytes()
    print("Python", sys.version, "field F_103[i], i^2=-1")
    print("planes.json sha256", hashlib.sha256(raw).hexdigest())
    doc = json.loads(raw)
    verify(doc)
    for field, expected in (("point", "inactive determinant"), ("inverse", "Jacobian preimage")):
        bad = json.loads(raw)["tables"][0]["points"][0]
        v = bad[field][2 if field == "point" else 0]
        v[0] = (v[0]+1) % P
        try:
            check_point(DATA[0], bad)
        except ValueError as err:
            require(str(err) == expected, "unexpected check")
        else:
            raise ValueError("corruption accepted")
    print("Rejected damaged point and damaged inverse. No completeness assertion.")
    print("seconds", time.monotonic()-start, "maxrss", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

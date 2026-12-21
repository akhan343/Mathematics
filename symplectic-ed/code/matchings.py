"""Search for split singleton and pair solutions at one diagonal integer datum.

The independent checker uses only the emitted matrices, the datum and the prime.
All computations in the search are in the prime field.
"""
import hashlib
from itertools import product
import json
from pathlib import Path
import random
import sys

P = 10007
SEED = 20261219
OUTPUT = Path(__file__).resolve().parents[1] / "certificates" / "matchings.json"
INV = [0] + [pow(i, -1, P) for i in range(1, P)]
SQRT = {i*i % P: i for i in range(1, (P+1)//2)}


def singletons():
    rng = random.Random(SEED)
    for a in rng.sample(range(1, P), P-1):
        # z^4 - a*z^3 + c*z - 1 = 0.
        roots = {}
        for z in range(1, P):
            c = (INV[z] + z*z*(a-z)) % P
            roots.setdefault(c, []).append(z)
        for c in sorted(roots):
            if c not in (0, a, P-a) and len(roots[c]) == 4:
                yield a, c, roots[c]


def pairs(x, y):
    a, c, _ = x
    if any((v*v-w*w) % P == 0 for v in x[:2] for w in y[:2]):
        return []
    result = []
    for swap, sign in product([False, True], [1, -1]):
        b, d = reversed(y[:2]) if swap else y[:2]
        b, d = sign*b, sign*d
        t = (c-d)*INV[(a-b) % P] % P
        h = (t+INV[t]) % P
        if not t or not h:
            return []
        v = (c+t*b)*INV[h] % P
        p = (h+v*v-2*t-b*v)*INV[(a-b) % P] % P
        q = (v-p) % P
        s = SQRT.get((p*q-t) % P)
        if not p or not q or not s:
            return []
        for z in (s, -s):
            # Multiply the second symplectic row pair by sign. Optionally
            # rotate the second coordinate through a quarter turn on both sides.
            X = [[p, z, 0, 0], [sign*z, sign*q, 0, 0],
                 [0, 0, q*INV[t], -z*INV[t]],
                 [0, 0, -sign*z*INV[t], sign*p*INV[t]]]
            if swap:
                perm, eps = [0, 3, 2, 1], [1, 1, 1, -1]
                X = [[X[i][j]*r*u for j, u in zip(perm, eps)] for i, r in zip(perm, eps)]
            result.append(X)
    return result


def select():
    chosen = []
    for n, point in enumerate(singletons(), 1):
        if all(pairs(x, point) for x in chosen):
            chosen.append(point)
        if len(chosen) == 4:
            return chosen, n
    raise RuntimeError("search exhausted")


def enumerate_points(points):
    def visit(indices, X):
        if not indices:
            yield [[v % P for v in row] for row in X]
            return
        i, *rest = indices
        for z in points[i][2]:
            X[i][i], X[i+4][i+4] = z, INV[z]
            yield from visit(rest, X)
        X[i][i] = X[i+4][i+4] = 0
        for j in rest:
            order = [i, j, i+4, j+4]
            for pair in pairs(points[i], points[j]):
                for k, u in enumerate(order):
                    for l, v in enumerate(order):
                        X[u][v] = pair[k][l]
                yield from visit([k for k in rest if k != j], X)
            for u, v in product(order, repeat=2):
                X[u][v] = 0
    return list(visit(range(4), [[0]*8 for _ in range(8)]))


def main():
    points, n = select()
    diagonal = [p[j] for j in (0, 1) for p in points]
    matrices = enumerate_points(points)
    data = json.dumps({"p": P, "diagonal": diagonal, "matrices": matrices},
                      separators=(",", ":")).encode() + b"\n"
    if "--check" in sys.argv:
        if OUTPUT.read_bytes() != data:
            raise RuntimeError("stored certificate differs from the search output")
    else:
        OUTPUT.write_bytes(data)
    print("Matching search seed", SEED, "prime", P, "split quartics considered", n)
    print("Matching datum", diagonal, "candidate count", len(matrices))
    print("Matching certificate SHA256", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()

"""Check the asymmetric solutions and Jacobian inverses by integer arithmetic."""
import itertools
import json
import math
from pathlib import Path
import resource
import sys
import time

start = time.monotonic()
if not __debug__:
    raise RuntimeError("run with assertions enabled")
path = Path(__file__).resolve().parents[1] / "certificates/asymmetric.json"
cert = json.loads(path.read_bytes())
p = cert["prime"]
assert p == 14564399 and all(p % i for i in range(2, math.isqrt(p)+1))
d = cert["datum"]
assert d == [a * pow(6, -1, p) % p for a in [2, -11, 13, 7, -8, 3]]
I = range(6)
J = [(i+3) % 6 for i in I]
e = [1, 1, 1, -1, -1, -1]
assert len(cert["solutions"]) == 4
seen, centers = set(), set()


def check(x, inv):
    assert len(x) == 36 and len(inv) == 36**2
    assert all(type(a) is int and 0 <= a < p for a in x + inv)
    assert all(x[i] for i in [1, 2, 4, 6, 12, 24])
    assert (x[1]**2 - x[6]**2) % p
    assert x[0] not in centers
    centers.add(x[0])
    w = [(d[k//6] if k % 7 == 0 else 0)-a for k, a in enumerate(x)]

    def symp(a, b, i, j):
        return sum(e[k]*a[6*k+i]*b[6*J[k]+j] for k in I)

    def residual(a, b, i, j):
        return -e[j]*sum(a[6*k+i]*b[6*k+J[j]] for k in I)

    for i, j in itertools.product(I, repeat=2):
        assert (symp(x, x, i, j)-e[i]*(J[i] == j)) % p == 0
        assert (residual(w, x, i, j)+residual(w, x, j, i)) % p == 0
        for l in range(36):
            h = inv[36*l:36*l+36]
            a = symp(h, x, i, j)+symp(x, h, i, j)
            b = residual(w, h, i, j)-residual(h, x, i, j)
            c = residual(w, h, j, i)-residual(h, x, j, i)
            assert (a+b+c) % p == int(l == 6*i+j)


for s in cert["solutions"]:
    for a, b, c, t in itertools.product([-1, 1], repeat=4):
        signs = [1, a, b, c, a*c, b*c]
        x = tuple(signs[i]*signs[j]*s["point"][6*i+j if t == 1 else 6*j+i] % p
                  for i, j in itertools.product(I, repeat=2))
        assert x not in seen
        seen.add(x)
    check(s["point"], s["inverse"])
print("Verified four seeds, 144 preimages and", len(seen), "distinct images modulo", p)
print("Python", sys.version.split()[0], "seconds", time.monotonic()-start,
      "maxrss", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

"""Discovery of four free sign orbits at one common prime.

A diagonal continuation, interpolation and prime search produce inputs for
check_asymmetric.py and Lean. Neither verifier assumes the candidate list
is complete or the reconstructed quartic describes a generic fiber.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import itertools
import json
import math
import platform
import resource
import sys
import time

import flint
from flint import acb, acb_mat, acb_poly, arb, ctx, fmpz, nmod_mat, nmod_poly
import numpy as np

from discover import Equations

ROOT = Path(__file__).resolve().parents[1]
DATA = [2, -11, 13, 7, -8, 3]
SEED = 20261220
I = range(6)
EDGES = list(itertools.combinations(I, 2))
CHAR = [0, 1, 2, 5, 4, 7]


def candidate(x):
    return ((np.abs(x) > 1e-6).sum() == 30
            and np.abs(np.abs(x) - np.abs(x.T)).max() > 1e-4)


def continuation(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != (
        "c3ca3ab27df838772c699bd07b57694cfa5f46fe7d999e985dc6d3e816c32a22"
    ):
        raise ValueError("incorrect input archive")
    f = np.load(path)
    u = f["U"].reshape(6, 6)
    rng = np.random.default_rng(SEED)
    d = np.diag(rng.standard_normal(6) + 1j*rng.standard_normal(6))*1.8
    eq = Equations(6)
    found = {}
    failed = 0
    for x in f["roots"]:
        y = eq.track(x, [u, d])
        if y is None:
            failed += 1
        else:
            found[tuple(y.round(5))] = y.reshape(6, 6)
    mixed = [x for x in found.values() if candidate(x)]
    samples = {tuple(x.diagonal().round(4)): x for x in mixed}
    print("seed", SEED, "binary64 paths", len(f["roots"]), "failed", failed,
          "endpoint bins", len(found), "asymmetric bins", len(mixed),
          "diagonal bins", len(samples), flush=True)
    v = np.diag(DATA)/6
    out = {}
    for x in samples.values():
        y = eq.track(x.ravel(), [d, v])
        if y is None or not candidate(y.reshape(6, 6)):
            continue
        for z in [y.reshape(6, 6), y.conj().reshape(6, 6)]:
            if not any(abs(z[0, 0] - e) < 1e-6 for e in out):
                out[z[0, 0]] = z
    print("target", DATA, "/ 6, second-leg paths", len(samples),
          "representatives including conjugates", len(out))
    if len(out) != 4:
        raise ValueError("tracking failed to produce four candidates")
    return out.values()


def refine(approx):
    j = acb_mat([[int(i+3 == k)-int(k+3 == i) for k in I] for i in I])
    u = acb_mat([[a*int(i == k) for k in I] for i, a in enumerate(DATA)])/6
    units = [acb_mat(6, 6, [int(i == k) for i in range(36)]) for k in range(36)]
    x = acb_mat(6, 6, list(approx.ravel()))

    def slope(h):
        r = ((u-x).transpose()*h-h.transpose()*x)*j
        m = h.transpose()*j*x
        return m-m.transpose()+r+r.transpose()

    for _ in range(8):
        a = (u-x).transpose()*x*j
        f = x.transpose()*j*x-j+a+a.transpose()
        jac = acb_mat([slope(h).entries() for h in units]).transpose()
        delta = jac.solve(acb_mat(36, 1, f.entries()))
        x = (x-acb_mat(6, 6, delta.entries())).mid()
    return x


def coordinates(x):
    # Four independent sign characters. Their squares and the
    # normalized symmetric and alternating entries are invariant.
    z = [x[0, i]+x[i, 0] for i in (1, 2, 4)]
    z.append((x[0, 1]-x[1, 0])/z[0])

    def weight(t):
        return math.prod(y for k, y in enumerate(z) if (t >> k) & 1)

    return ([a*a for a in z] + [x[i, i] for i in I] +
            [(x[i, j]+s*x[j, i])/weight(CHAR[i] ^ CHAR[j] ^ (8 if s < 0 else 0))
             for i, j in EDGES for s in (1, -1)])


def recover(xs):
    zs = [x[0, 0] for x in xs]

    def product(ys):
        p = acb_poly([1])
        for z in ys:
            p *= acb_poly([-z, 1])
        return p

    def rat(z):
        x = Fraction(str(z.real.mid().fmpq())).limit_denominator(10**240)
        if not abs(z-acb(x.numerator)/x.denominator) < arb("1e-560"):
            raise ArithmeticError("unreliable reconstruction")
        return x

    def coefficients(p):
        return [rat(p[i]) for i in range(4)]

    q = coefficients(product(zs)) + [Fraction(1)]
    print("quartic, ascending", list(map(str, q)))
    # Interpolate the invariants multiplied by q' at each point.
    basis = [product(zs[:i] + zs[i+1:]) for i in range(4)]
    rows = zip(*map(coordinates, xs))
    return [q] + [coefficients(sum((a*f for a, f in zip(row, basis)),
                                   acb_poly([]))) for row in rows]


def clear(row):
    d = math.lcm(*(a.denominator for a in row))
    return [int(a*d) for a in row], d


def split_prime(rows, limit=15000000):
    bad = math.prod(d for a, d in rows)
    mask = bytearray([1])*(limit+1)
    counts = [0]*5
    for p in range(2, limit):
        if not mask[p]:
            continue
        mask[2*p::p] = bytes(limit//p-1)
        if bad % p == 0:
            continue
        f = nmod_poly(rows[0][0], p)
        roots = f.roots()
        if len(roots) != 4:
            continue
        counts[0] += 1
        q = f.derivative()
        for i in range(1, 5):
            a, d = rows[i]
            g = nmod_poly(a, p)
            if not all(pow(int(g(t))*int(q(t))*d*rows[0][1], (p-1)//2, p) == 1
                       for t, _ in roots):
                break
            counts[i] += 1
        else:
            print("prime", p, "quartic and successive square tests", counts)
            return p, sorted(int(t) for t, _ in roots)
    raise ArithmeticError("no splitting prime")


def reconstruct(rows, p, t):
    q = nmod_poly(rows[0][0], p).derivative()
    v = [int(nmod_poly(a, p)(t))*pow(int(q(t))*d, -1, p)*rows[0][1] % p
         for a, d in rows[1:]]
    z = [int(fmpz(a).sqrtmod(p)) for a in v[:4]]

    def weight(t):
        return math.prod(y for k, y in enumerate(z) if (t >> k) & 1) % p

    x = nmod_mat(6, 6, p)
    for i in I:
        x[i, i] = v[i+4]
    for l, (i, j) in enumerate(EDGES):
        a = weight(CHAR[i] ^ CHAR[j])*v[10+2*l]
        b = weight(CHAR[i] ^ CHAR[j] ^ 8)*v[11+2*l]
        x[i, j] = (a+b)*pow(2, -1, p) % p
        x[j, i] = (a-b)*pow(2, -1, p) % p
    return x


def certify(p, data, x):
    u = nmod_mat([[a*int(i == k) for k in I] for i, a in enumerate(data)], p)
    j = nmod_mat([[int(i+3 == k)-int(k+3 == i) for k in I] for i in I], p)
    a = (u-x).transpose()*x*j
    if a != -a.transpose() or x.transpose()*j*x != j:
        raise ValueError("incorrect modular point")
    rows = []
    for i in range(36):
        h = nmod_mat(6, 6, [int(i == k) for k in range(36)], p)
        b = ((u-x).transpose()*h-h.transpose()*x)*j
        m = h.transpose()*j*x
        rows.append((m-m.transpose()+b+b.transpose()).entries())
    jac = nmod_mat(rows, p)
    return dict(point=list(map(int, x.entries())),
                inverse=list(map(int, jac.inv().entries())))


if __name__ == "__main__":
    start = time.monotonic()
    ctx.prec = 2400
    print(platform.platform(), sys.version, "numpy", np.__version__,
          "python-flint", flint.__version__, "bits", ctx.prec)
    raw = continuation(Path(sys.argv[1]))
    rows = list(map(clear, recover([refine(x) for x in raw])))
    p, roots = split_prime(rows)
    d = [a*pow(6, -1, p) % p for a in DATA]
    out = [certify(p, d, reconstruct(rows, p, t)) for t in roots]
    result = dict(prime=p, datum=d, solutions=out)
    if result != json.loads((ROOT / "certificates/asymmetric.json").read_bytes()):
        raise ValueError("does not reproduce the saved matrices")
    print("roots", roots, "four certificates matched")
    print("seconds", time.monotonic()-start,
          "maxrss", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

"""Mirror-fixed fibers at the test diagonals in characteristic 1009.

Run from the project directory with a C++17 compiler and python-flint.
Regenerate the candidate files using --write. The default compares them.
Run mirror_route_check.py independently to check the lower bounds.
"""
from io import StringIO
from itertools import combinations_with_replacement
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import flint
from flint import nmod_poly as Poly
from projective import D, M, frame, p


HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "mirror_route_packets.json"
SEEDS = [5309, 107, 1201]


def require(b, text):
    if not b:
        raise ArithmeticError(text)


def basis(m):
    """Obtain linear coordinates for the block diagonal matrices in the orbit slice."""
    active = [i for i in range(8) if i % 4 < m]
    j, d = M(8, 8, p), M(8, 8, p)
    matrices, weights = [M(8, 8, p)], [0]  # homogenizer
    for i in active:
        j[i, i ^ 4], d[i, i] = 1 if i < 4 else -1, D[i]
        x = M(8, 8, p)
        x[i, i] = 1
        matrices.append(x)
        weights.append(0)
    for x, w in zip(*frame()):
        if not w & 16 and w % 16 < 2 ** m:
            matrices.append(x)
            weights.append(w & 15)

    def orbit(x):
        a = d*x - x.transpose()*d
        return a*j+j*a

    cols = []
    for a, b in ((a, b) for a in active for b in active if a//4 == b//4):
        x = M(8, 8, p)
        x[a, b] = 1
        cols.append(orbit(x).entries()+orbit(x.transpose()).entries())
    dim = len(cols)-M(cols, p).rank()
    require(len(matrices)-1 == dim == M([x.entries() for x in matrices], p).rank(),
            "linear span")
    require(all(not orbit(x.transpose()).rank() and not orbit(x).rank() for x in matrices),
            "linear equations")
    return matrices, weights, j, d


def prepare(m):
    """Generate all homogeneous quadratic coefficients and multiplication tables."""
    b, weights, j, d = basis(m)
    n = len(b)

    def quad(x, z):
        a = (z*d-x).transpose()*x*j
        return x.transpose()*j*x-(z*z)*j+a+a.transpose()

    dual = [x.transpose() for x in b]

    def coeff(i, k, t=False):
        b0 = dual if t else b
        if i == k:
            return quad(b0[i], int(i == 0))
        return quad(b0[i]+b0[k], int(i == 0))-coeff(i, i, t)-coeff(k, k, t)

    cols = sorted(combinations_with_replacement(range(n), 2), reverse=True)
    mat = M([coeff(i, k).entries()+coeff(i,k,True).entries() for i, k in cols], p).transpose()
    r, rank = mat.rref()
    pivot = {next(k for k in range(len(cols)) if r[i, k]): i for i in range(rank)}
    free = {c: k for k, c in enumerate(j for j in range(len(cols)) if j not in pivot)}
    wt = [weights[i] ^ weights[k] for i, k in cols]
    stream = StringIO()
    print(n, len(free), file=stream)
    print(*weights, file=stream)
    print(*(wt[j] for j in free), file=stream)
    for i in range(n):
        for j in range(n):
            k = cols.index(tuple(sorted((i, j))))
            if k in free:
                print(1, free[k], 1, file=stream)
            else:
                v = [(l, -int(r[pivot[k], t]) % p) for t, l in free.items() if r[pivot[k], t]]
                require(all(wt[t] == wt[k] for t in free if r[pivot[k], t]), "weight")
                print(len(v), *(c for u in v for c in u), file=stream)
    return n, cols, mat, stream.getvalue()


def solve(binary, m):
    n, cols, mat, text = prepare(m)
    seeds = SEEDS if m == 4 else SEEDS[:1]
    print("rank", m, "n", n-1, "seeds", seeds, flush=True)
    command = [str(binary), *(str(s) for s in seeds)]
    proc = subprocess.run(command, input=text, capture_output=True, check=True, text=True)
    print(proc.stderr, end="")
    lines = iter(proc.stdout.splitlines())
    upper = int(next(lines))

    def read():
        return list(map(int, next(lines).split()))

    def poly():
        return Poly(read(), p)

    t = Poly([0, 1], p)
    previous, records = [], []
    total = 0
    for seed in seeds:
        lam = read()
        require(len(lam) == n and lam[0] == 0, "lambda")
        f = poly()
        h, inv, _ = poly().xgcd(f)
        require(h.is_one() and f.gcd(f.derivative()).is_one(), "discovery projection")
        y = [Poly([1], p)] + [(inv*poly()) % f for _ in range(1, n)]
        good = f.gcd(sum(a*b for a, b in zip(y, lam))-t)
        words = [y[i]*y[j] % f for i, j in cols]
        for row in mat.tolist():
            if any(row):
                good = good.gcd(sum(int(c)*q for c, q in zip(row, words) if c))
        valid = good.degree()
        for a, b in previous:
            projection = sum(c*d for c, d in zip(y, a))
            good = good // good.gcd(b.compose_mod(projection, good))
        require(good.degree() > 0, "empty packet")
        previous.append((lam, good))
        total += good.degree()
        print("seed", seed, "projected degree", f.degree(), "valid", valid,
              "retained", good.degree(), "total", total)
        records.append(dict(polynomial=list(map(int, good.coeffs())), projection=lam[1:],
                            coordinates=[list(map(int, (x % good).coeffs())) for x in y[1:]]))
    require(total == upper, "gap between affine bound and candidates")
    print("affine length upper bound", upper)
    return records



def run():
    cxx = os.getenv("CXX", "c++")
    print("compiler", subprocess.check_output([cxx, "--version"], text=True).splitlines()[0])
    with TemporaryDirectory() as root:
        binary = Path(root)/"quotient"
        subprocess.run([cxx, "-std=c++17", "-O3", str(HERE/"joint_affine.cpp"), "-o", str(binary)],
                       check=True)
        result = dict(p=p, diagonal=D, ranks=[solve(binary, m) for m in range(1, 5)])
    text = json.dumps(result, separators=(",", ":"))+"\n"
    if sys.argv[1:] == ["--write"]:
        OUTPUT.write_text(text)
        print("regenerated", OUTPUT.name)
    else:
        require(not sys.argv[1:], "usage: python3 code/mirror_route_affine.py [--write]")
        require(text == OUTPUT.read_text(), "candidate data changed")
        print("all coefficients agree with", OUTPUT.name)


if __name__ == "__main__":
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__,
          "exact arithmetic", p, "paired prefixes of", D)
    run()
    print("seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB), self",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "children",
          resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

"""Unsaturated degree-ten Hilbert bounds in two sign sectors.

Use Python with python-flint and a C++17 compiler. Run this file from the
SP-03 project root. Both the whole homogenized ring and its section at z=0
are computed with no calls to sat(). The reported numbers transfer by
nonvanishing minors as upper bounds for the homogeneous dimensions. Closing
the affine estimate requires a separate lower bound for the boundary.
"""
from io import StringIO
from itertools import combinations_with_replacement
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import flint
from flint import nmod_mat as Mat

CODE = Path("code").resolve()
sys.path.insert(0, str(CODE))
import joint_affine
import mirror_route_affine
from projective import D, p

SECTORS = {
    "mirror": (mirror_route_affine, (4064, 1520)),
    "symmetric": (joint_affine, (5008, 2224)),
}
DEGREE = 10


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def tables(sector, boundary):
    module, _ = SECTORS[sector]
    b, weights, j, d = module.basis(4)
    if sector == "mirror":
        # Use both the paired characters and the transpose sign.
        for i, x in enumerate(b):
            if x.transpose() != x:
                require(x.transpose() == -x, "transpose character")
                weights[i] |= 16
    if boundary:
        b, weights = b[1:], weights[1:]
    n = len(b)
    require(len(weights) == n and weights[0] == 0, "degree one")

    def quad(x, z):
        def full(y):
            a = (z*d-y).transpose()*y*j
            return (y.transpose()*j*y-(z*z)*j+a+a.transpose()).entries()
        return full(x) + full(x.transpose()) if sector == "mirror" else full(x)

    columns = sorted(combinations_with_replacement(range(n), 2), reverse=True)
    squares = [quad(x, int(i == 0 and not boundary)) for i, x in enumerate(b)]

    def col(i, k):
        if i == k:
            return squares[i]
        q = quad(b[i]+b[k], int(i == 0 and not boundary))
        return [c-a-t for c, a, t in zip(q, squares[i], squares[k])]

    mat = Mat([col(i, k) for i, k in columns], p).transpose()
    r, rank = mat.rref()
    pivot = {next(k for k in range(len(columns)) if r[i, k]): i for i in range(rank)}
    free = {j: i for i, j in enumerate(k for k in range(len(columns)) if k not in pivot)}
    wt = [weights[i] ^ weights[k] for i, k in columns]
    stream = StringIO()
    print(n, len(free), file=stream)
    print(*weights, file=stream)
    print(*(wt[j] for j in free), file=stream)
    for i in range(n):
        for j in range(n):
            k = columns.index(tuple(sorted((i, j))))
            if k in free:
                print(1, free[k], 1, file=stream)
            else:
                v = [(l, -int(r[pivot[k], t]) % p) for t, l in free.items() if r[pivot[k], t]]
                require(all(wt[t] == wt[k] for t in free if r[pivot[k], t]), "grading")
                print(len(v), *(c for pair in v for c in pair), file=stream)
    return stream.getvalue()


def compile_unsaturated(tmp):
    src = (CODE / "joint_affine.cpp").read_text()
    begin = src.index("    while (sat())")
    # Preserve the degree-two initialization and ordinary multiplication step.
    # The affine stopping test, dehomogenization and all saturation are omitted.
    src = src[:begin] + """
    cerr << "degree " << d << " dimension " << cu.size()
         << " CPU seconds " << double(clock()) / CLOCKS_PER_SEC << endl;
    if (d == 10) {
      cout << cu.size() << endl;
      return 0;
    }
    step();
  }
  return 1;
}
"""
    source = tmp / "homogeneous.cpp"
    binary = tmp / "homogeneous"
    source.write_text(src)
    cxx = os.getenv("CXX", "c++")
    print(subprocess.check_output([cxx, "--version"], text=True).splitlines()[0])
    subprocess.run([cxx, "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
    return binary


def run(sectors):
    print("Python", sys.version.split()[0], platform.platform(), platform.machine(),
          "python-flint", flint.__version__)
    print("Exact arithmetic modulo", p, "diagonal", D, "deterministic, no seed")
    with TemporaryDirectory() as path:
        binary = compile_unsaturated(Path(path))
        for sector in sectors:
            _, expected = SECTORS[sector]
            for boundary, bound in enumerate(expected):
                print(sector, "boundary" if boundary else "homogenized", flush=True)
                data = tables(sector, bool(boundary))
                before = time.monotonic()
                r = subprocess.run([str(binary), "degree"], input=data, capture_output=True,
                                   text=True, check=True)
                print(r.stderr, end="")
                print("elapsed seconds", time.monotonic()-before, flush=True)
                require(int(r.stdout) == bound, "unexpected bound")
    print("All requested degree", DEGREE, "upper bounds checked")
    print("No lower bound on the boundary is asserted.")


if __name__ == "__main__":
    start = time.monotonic()
    run(sys.argv[1:] or SECTORS)
    print("total seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          "self", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "children", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

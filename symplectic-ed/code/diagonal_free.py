"""Numerical discovery of free orbits via diagonal transfers and twists.

Run from the project directory, with VECLIB_MAXIMUM_THREADS=1.  Input is
certificates/diagonal-orbits.npz.  Output goes only to the build directory.
Certify separately with code/check_diagonal_orbits.py on the saved file.
"""
import ctypes as ct
import hashlib
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

import numpy as np
import diagonal_orbits as do
from verify import exact


FOLDER = Path("build/cases/13")
STARTS = Path("certificates/diagonal-orbits.npz")
G = np.diag(np.array([1.25+.25j, 1.5+1.5j, .5-1.5j, .25-2.5j,
                      -2-.25j, 2.5-1j, 1+1.25j, -2+2.5j]))
SEED = 113355


def compile_driver():
    lib = FOLDER / "free_loops.so"
    flags = (["-mcpu=native", "-dynamiclib"] if sys.platform == "darwin" else
             ["-march=native", "-shared", "-fPIC", "-pthread"])
    subprocess.run(["clang++", "-O3", "-std=c++17", "-ffast-math",
                    "-fno-finite-math-only", *flags, "code/diagonal_cross.cpp",
                    "-o", str(lib)], check=True)
    dll = ct.CDLL(str(lib.resolve()))
    run = dll.cross_diag
    run.argtypes = [ct.c_int, ct.c_int, *([ct.c_void_p]*4), ct.c_int]
    run.restype = None
    return run


def ray(run, rng, src, y, step):
    n = len(y)
    xs = y.copy(order="C")
    ds = step*(rng.normal(size=(n, 1, 8)) + 1j*rng.normal(size=(n, 1, 8)))
    mid = (src+G)*.5 + np.eye(8)*ds
    ab = np.ascontiguousarray(np.stack((np.broadcast_to(src, mid.shape), mid), 1))
    cost = np.zeros(n, dtype=np.int32)
    run(n, 4, xs.ctypes.data, G.ctypes.data, ab.ctypes.data, cost.ctypes.data, 1400)
    return xs[cost > 0]


def fresh(batch, known):
    z = do.new_points(do.select(batch), known)
    y = []
    for x0 in z:
        try:
            a = do.polish(x0)
            if np.max(abs(a-x0)) < .1:
                y.append(a)
        except (ValueError, np.linalg.LinAlgError, OverflowError):
            pass
    if not y:
        return known
    y = do.new_points(do.select(np.array(y)), known)
    y = y[np.min([do.norm(y*y0-y) for y0 in do.SIGNS[1:]], 0) > 1e-7]
    return np.concatenate((known, y))


def main(rounds=33):
    start = time.perf_counter()
    print(platform.platform(), "Python", platform.python_version(),
          "NumPy", np.__version__, "flint", do.flint.__version__)
    print(subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0])
    print("discovery only, binary64, four workers, cap 1400, seed", SEED,
          "reset before round 27, rounds", rounds)
    FOLDER.mkdir(parents=True, exist_ok=True)
    run = compile_driver()
    print("input", STARTS, hashlib.sha256(STARTS.read_bytes()).hexdigest())
    f = np.load(STARTS, allow_pickle=False)
    x = f["centers"][f["stabilizers"] == 0]
    d = np.diag(f["diagonal"])
    print(len(x), "input representatives, new diagonal", np.diag(G))
    # do.polish uses the module parameter for the Newton equations.
    do.PARAM = exact(G.reshape(-1))
    pts = np.empty((0, 8, 8), complex)
    for k in range(rounds):
        if k in (0, 26):
            rng = np.random.default_rng(SEED)
        if k < 4:
            y = ray(run, rng, d, x, .15*k)
        elif k % 3 and k < 26:
            y = ray(run, rng, G, pts, [.18, .32, .45, .66][k % 4])
        else:
            signs = rng.choice([1, -1], 4)
            h = 1j*np.r_[signs, -signs]
            y = ray(run, rng, np.diag(h)@G, h[None, :, None]*pts, .2)
        pts = fresh(y, pts)
        print("round", k+1, "returns", len(y), "total", len(pts),
              "time", time.perf_counter()-start, flush=True)
    out = FOLDER / ("free-%d.npz" % rounds)
    np.savez(out, diagonal=np.diag(G), centers=pts,
             stabilizers=np.zeros(len(pts), dtype="uint8"))
    print("output", out, "bytes", out.stat().st_size,
          "sha256", hashlib.sha256(out.read_bytes()).hexdigest())
    print("seconds", time.perf_counter()-start,
          "maxrss (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 33)


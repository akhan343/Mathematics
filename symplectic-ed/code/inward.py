"""Exploratory numerical census on a shrinking rank-four ray.

Run from symplectic-ed with the archived rank-four data in build/data.
Numerical clusters can merge, split or switch. No certificates are issued.
"""
import ctypes as ct
import platform
import resource
import subprocess
import sys
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.spatial import cKDTree


def track(size=None):
    start = perf_counter()
    target = Path("build/inward.so")
    flags = (["-mcpu=native", "-dynamiclib"] if sys.platform == "darwin" else
             ["-march=native", "-shared", "-fPIC", "-pthread"])
    subprocess.run(["clang++", "-O3", "-std=c++17", "-ffast-math",
                    "-fno-finite-math-only", *flags, "code/inward.cpp",
                    "-o", str(target)], check=True)
    work = ct.CDLL(str(target.resolve())).inward
    work.argtypes = [ct.c_int, ct.c_int, *([ct.c_void_p]*4),ct.c_int,ct.c_int]
    work.restype = None
    archive = np.load("build/data/rank4.npz")
    additions = np.load("certificates/expanded.npz")
    U = np.ascontiguousarray(archive["U"], dtype=np.complex128)
    assert U.shape == (64,) and np.array_equal(U, additions["U"])
    rows = np.ascontiguousarray(np.vstack((archive["roots"], additions["roots"]))[:size],
                                dtype=np.complex128)
    n, steps, cap, jobs = len(rows), 12, 180, 5
    assert rows.shape == (n,64)
    out = np.zeros((steps,n,64), dtype=np.complex128)
    cost = np.zeros((steps,n), dtype=np.int32)
    print(platform.platform(), "Python",platform.python_version(),"NumPy",np.__version__)
    print(subprocess.check_output(["clang++","--version"],text=True).splitlines()[0])
    print("binary64, deterministic, no random seed, no certificates")
    print("input",n,"halvings",steps,"work cap per leg",cap,"threads",jobs,flush=True)
    work(n,jobs,rows.ctypes.data,U.ctypes.data,out.ctypes.data,cost.ctypes.data,steps,cap)
    np.savez("build/inward.npz", cost=cost, out=out, U=U)
    print("path seconds",perf_counter()-start,flush=True)
    J = np.kron([[0.,1.],[-1.,0.]], np.eye(4))
    for d in range(steps):
        u = U.reshape(8,8)*2.**(-1-d)
        good = cost[d]>0
        y = out[d,good].reshape(-1,8,8)
        z = y.transpose(0,2,1)
        a = z @ J @ y - J
        b = (u.T - z) @ y @ J
        norm = lambda A: np.max(np.abs(A),axis=(1,2))
        valid = (norm(a)<1e-6) & (norm(b+b.transpose(0,2,1))<1e-6)
        ranktest = np.zeros(5, dtype=int)
        if d >= 1:
            v = out[d-1,good][valid].reshape(-1,8,8)
            ratios = np.linalg.svd(y[valid],compute_uv=False) / np.linalg.svd(v,compute_uv=False)
            ranktest = np.bincount(np.sum(ratios[:,:4]>1.5,axis=1), minlength=5)
        print("k",d+1,"paths",len(y),"residual",int(valid.sum()),"growth histogram",ranktest)
        if d in (6,9,11) and valid.any():
            # The first four entries serve only as a clustering heuristic.
            pts = y[valid].reshape(-1,64)[:,:4].copy().view(float)
            pairs = cKDTree(pts).query_pairs(1.e-5)
            repeated = {max(i,j) for i,j in pairs}
            x = y[valid][[j for j in range(len(pts)) if j not in repeated]]
            val = np.sum((x-u)**2,axis=(1,2))
            print("clusters",len(x),"within 0.2 of levels",
                  [(i, int(np.sum(abs(val-i)<0.2))) for i in (-8,-4,0,4,8)])
    print("wall seconds", perf_counter()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    track(int(sys.argv[1]) if len(sys.argv)>1 else None)

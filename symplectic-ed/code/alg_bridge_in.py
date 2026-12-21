"""Probe escaping directions at diagonal data. These paths do not certify roots."""
from pathlib import Path
from time import perf_counter
import ctypes as ct
import platform
import resource
import subprocess
import sys
import numpy as np
from scipy.spatial import cKDTree


def track(size=None):
    start = perf_counter()
    folder = Path("build/alg-bridge")
    folder.mkdir(exist_ok=True,parents=True)
    lib = folder / "alg_bridge_in.so"
    flags = (["-mcpu=native", "-dynamiclib"] if sys.platform == "darwin" else
             ["-march=native", "-shared", "-fPIC", "-pthread"])
    subprocess.run(["clang++", "-O3", "-std=c++17", "-ffast-math",
                    "-fno-finite-math-only", *flags, "code/alg_bridge_in.cpp",
                    "-o", str(lib)], check=True)
    work = ct.CDLL(str(lib.resolve())).line
    work.argtypes = [ct.c_int, ct.c_int, *([ct.c_void_p]*5),ct.c_int,ct.c_int]
    work.restype = None
    archive = np.load("build/data/rank4.npz")
    additions = np.load("certificates/returned.npz")
    u = np.ascontiguousarray(archive["U"], dtype=np.complex128)
    d = np.diag([1,5,12,70,23,68,83,37]) * ((3+4j)/80)
    assert u.shape == (64,) and np.array_equal(u, additions["U"])
    rows = np.ascontiguousarray(np.vstack((archive["roots"], additions["roots"]))[:size],
                                dtype=np.complex128)
    n, steps, cap, jobs = len(rows), 17, 350, 4
    assert rows.shape == (n,64)
    out = np.zeros((steps,n,64), dtype=np.complex128)
    cost = np.zeros((steps,n), dtype=np.int32)
    print(platform.platform(), "Python",platform.python_version(),"NumPy",np.__version__)
    print(subprocess.check_output(["clang++","--version"],text=True).splitlines()[0])
    print("binary64, deterministic, no random seed, no certificates")
    print("input",n,"halvings",steps-1,"plus endpoint, work cap per leg",cap,"threads",jobs)
    print("D",np.diag(d),flush=True)
    work(n,jobs,rows.ctypes.data,u.ctypes.data,d.ctypes.data,out.ctypes.data,cost.ctypes.data,steps,cap)
    np.savez(folder/"line.npz",cost=cost,out=out,U=u,D=d)
    print("path seconds",perf_counter()-start,flush=True)
    J=np.kron([[0.,1.],[-1.,0.]],np.eye(4))
    for k in range(steps):
        t=0 if k==steps-1 else 2.**(-k-1)
        a=d+t*(u.reshape(8,8)-d)
        good=cost[k]>0
        y=out[k,good].reshape(-1,8,8)
        z=y.transpose(0,2,1)
        b=(a.T-z)@y@J
        norm=lambda x:np.max(np.abs(x),axis=(1,2))
        valid=(norm(z@J@y-J)<1.e-6)&(norm(b+b.transpose(0,2,1))<1.e-6)
        counts=np.zeros(6,dtype=int)
        if k>=1:
            v=out[k-1,good][valid].reshape(-1,8,8)
            growth=norm(y[valid])/norm(v)
            counts=np.histogram(growth,[0,.9,1.1,1.3,1.5,1.85,np.inf])[0]
        print("k",k+1,"paths",len(y),"residual",int(valid.sum()),
              "max-norm ratios at bin edges 0 .9 1.1 1.3 1.5 1.85 inf",counts)
        if k==steps-1 and valid.any():
            pts=y[valid].reshape(-1,64).copy().view(float)
            pairs=cKDTree(pts).query_pairs(1.e-5)
            repeated={max(i,j) for i,j in pairs}
            print("heuristic clusters at diagonal",len(pts)-len(repeated))
    print("wall seconds",perf_counter()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    track(int(sys.argv[1]) if len(sys.argv)>1 else None)

"""Reproduce one of the rank-four triangular loop experiments. Discovery only.

From symplectic-ed, use python3 code/schur.py <run>. The original
verification code decides whether any candidate can be accepted.
"""
import ctypes as ct
from pathlib import Path
import subprocess
import sys
import resource
from time import perf_counter
import numpy as np
from scipy.spatial import cKDTree
from discover import refine
from verify import check, exact

# Method, NumPy seed, number of batches, perturbation scale, work limit.
RUNS = [
    (1, 82541, 40, 0.17, 350),
    (1, 93144, 100, 0.04, 300),
    (2, 815613, 100, 0.36, 390),
    (3, 78145, 130, 0.155, 270),
    (4, 1439, 10, 0.033, 310),
    (5, 31392, 320, 0.225, 320),
    (6, 178211, 56, 0.17, 380),
    (7, 774421, 256, 0.218, 440),
    (8, 293144, 274, 0.176, 470),
    (7, 837121, 210, 0.267, 560),
]

def compile_tracker(method):
    target = Path(f"build/polar/v{method}.dylib")
    target.parent.mkdir(parents=True, exist_ok=True)
    system = ["-mcpu=native", "-dynamiclib"] if sys.platform == "darwin" else [
        "-march=native", "-shared", "-fPIC", "-pthread"]
    subprocess.run(["clang++", "-O3", "-std=c++17", "-ffast-math",
                    "-fno-finite-math-only", *system, f"-DMETHOD={method}",
                    "code/schur.cpp", "-o", str(target)], check=True)
    call = ct.CDLL(str(target.resolve())).explore
    call.argtypes = [ct.c_int, ct.c_int, *([ct.c_void_p]*4), ct.c_int]
    call.restype = None
    return call

def starting_indices(roots, method):
    ids = np.arange(len(roots))
    high = np.max(abs(roots), axis=1)
    if method == 3:
        return ids[28600:]
    if method == 4:
        return ids[high > 60]
    if method == 6:
        return ids[high > 15]
    if method == 7:
        return ids[(high > 2) & (high < 60)]
    if method == 8:
        return ids[(high > 8) & (high < 140)]
    return ids

def project(x):
    return x[:, :3].copy().view(float)

def search(index):
    if not 1 <= index <= len(RUNS):
        raise ValueError(index)
    method,seed,batches,scale,cap = RUNS[index-1]
    run = compile_tracker(method)
    outfile = Path(f"build/polar/t{index}.npz")
    stamp = perf_counter()
    a = np.load('build/data/rank4.npz')
    b = np.load('certificates/extra.npz')
    U = np.ascontiguousarray(a['U'])
    assert (U == b['U']).all()
    u = exact(U)
    allx = np.concatenate([a['roots'], b['roots']])
    tree = cKDTree(project(allx))
    size = 512
    pool = starting_indices(allx, method)
    tol = {1:1e-6,2:2e-5,3:5e-4,4:2e-5,5:5e-4}.get(method,1e-4)
    workers = 5
    rand=np.random.default_rng(seed)
    print('numpy', np.__version__, 'seed',seed, 'binary64',size,batches,'scale',scale,'cap',cap,flush=True)
    add=[]
    fail=other=unverified=total=0
    for j in range(batches):
        ids=pool[rand.integers(len(pool),size=size)]
        path=U+scale*(rand.normal(size=(size,2,64))+1j*rand.normal(size=(size,2,64)))
        y = np.ascontiguousarray(allx[ids])
        L = np.ascontiguousarray(path)
        cost = np.empty(size, dtype=np.int32)
        if (y.shape != (size,64) or L.shape != (size,2,64) or U.shape != (64,)
                or not U.dtype == L.dtype == y.dtype == np.complex128):
            raise ValueError("unexpected rank-four arrays")
        run(size,workers,y.ctypes.data,U.ctypes.data,L.ctypes.data,cost.ctypes.data,cap)
        ix=cost>0
        fail+=int(sum(~ix))
        total+=size
        y=y[ix]
        dist, match=tree.query(project(y),p=np.inf)
        other+=int(sum(ids[ix]!=match))
        for i in np.nonzero(dist>tol*(1+np.max(abs(y),axis=1)))[0]:
            try:
                if method>=3 and max(abs(y[i]-allx[match[i]]))<.005*(1+max(abs(y[i]))): continue
                r=refine(8,U,y[i])
                if tree.query(project(r[None]),p=np.inf)[0][0]<1.e-8*(1+max(abs(r))): continue
                if any(max(abs(r-x))<1.e-8*(1+max(abs(r))) for x in add):continue
                rad=check(8,u,r,None)
            except (ArithmeticError,ValueError,np.linalg.LinAlgError):
                unverified+=1
                continue
            add.append(r)
            print('candidate',j*size+np.nonzero(ix)[0][i],'magnitude',max(abs(r)), 'r',rad,flush=True)
            np.savez(outfile,U=U,roots=np.asarray(add))
        if j%10==0 or j==batches-1:
            print(total,'failed',fail, 'different',other,'contraction_failed',unverified, 'new',len(add),
                  'cost (median)',np.median(abs(cost)),'seconds',perf_counter()-stamp,
                  'maxrss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

    np.savez(outfile,U=U,roots=np.asarray(add).reshape(-1,64))

if __name__ == "__main__":
    search(int(sys.argv[1]))


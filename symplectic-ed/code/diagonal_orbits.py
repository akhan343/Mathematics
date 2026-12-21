"""Numerical discovery of nonsplit orbits with no signed-transpose symmetry.
Run alg_bridge_in.py, alg_bridge_probe.py first. The check is independent.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import ctypes as ct
import platform
import resource
import subprocess
import sys
import time
import flint
import numpy as np
from verify import exact, system

FOLDER = Path("build/alg-bridge")
BASE = np.array([1,5,12,70,23,68,83,37])
DATA = np.diag(BASE) * ((3+4j)/80)
PARAM = exact(DATA.reshape(-1))
SIGNS = []
for a,b,c,h in product([1,-1],repeat=4):
    diag = np.array([1,a,b,c,h,h*a,h*b,h*c],dtype=float)
    SIGNS.append(diag[:,None]*diag[None,:])


def polish(x):
    x = np.ascontiguousarray(x.reshape(-1))
    for _ in range(4):
        d,p,q,f,g = system(8,PARAM,x)
        a = (np.array(p,float)+1j*np.array(q,float))/float(d)
        y = (np.array(f,float)+1j*np.array(g,float))/float(d**2)
        z = x - np.linalg.solve(a,y)
        if np.array_equal(z,x):
            break
        x = z
    return x.reshape(8,8)


def norm(x):
    return np.max(abs(x),axis=(1,2))


def select(a):
    if not len(a):
        return a
    mask = np.min([norm(a-a.transpose(0,2,1)*s) for s in SIGNS],axis=0)>1e-5
    full = np.all(np.max(abs(a.reshape(-1,2,4,2,4)),axis=(1,3))>1e-5,axis=(1,2))
    return a[mask & full]


def score(a):
    p = (np.arange(64)+1)/64+np.sin(1.32*np.arange(64))*1j
    return np.max([((q*s).reshape(-1,64)@p).real for q in
                   (a,a.transpose(0,2,1)) for s in SIGNS],axis=0)


def new_points(a, known):
    if not len(a):
        return a
    vals = score(a)
    order = vals.argsort()
    out = order[np.r_[True, np.diff(vals[order])>1e-7]]
    if len(known):
        out = out[np.min(abs(vals[out][:,None]-score(known)[None,:]),axis=1)>1e-7]
    return a[out]


def report(a):
    sizes = Counter(sum((norm(a-s*a)<1e-7).astype(int) for s in SIGNS))
    print("candidates",len(a),"estimated stabilizers",
          sorted((int(k),v) for k,v in sizes.items()),flush=True)


def main(limit):
    start = time.perf_counter()
    print(platform.platform(),"Python",platform.python_version(),"NumPy",np.__version__,
          "python-flint",flint.__version__)
    print(subprocess.check_output(["clang++","--version"],text=True).splitlines()[0])
    print("discovery only, binary64, four workers, cap 1000, seed 184731, rounds",limit)
    lib = FOLDER / "diagloops.so"
    flags = (["-mcpu=native","-dynamiclib"] if sys.platform == "darwin" else
             ["-march=native","-shared","-fPIC","-pthread"])
    subprocess.run(["clang++","-O3","-std=c++17","-ffast-math",
                    "-fno-finite-math-only",*flags,"code/diagonal_cross.cpp","-o",str(lib)],check=True)
    dll = ct.CDLL(str(lib.resolve()))
    run = dll.explore
    run.argtypes = [ct.c_int,ct.c_int,*([ct.c_void_p]*4),ct.c_int]
    run.restype = None
    dll.cross_diag.argtypes = run.argtypes
    dll.cross_diag.restype = None
    initial = np.load(FOLDER/"reps.npy")
    y = select(initial)
    print("initial",len(initial),"before polishing",len(y))
    z = select(np.array([polish(x) for x in y]))
    pts = new_points(z,[])
    report(pts)
    np.save(FOLDER/"orbit-0.npy",pts)
    rng = np.random.default_rng(184731)
    for k in range(limit):
        n = len(pts)
        xs = pts.copy(order="C")
        step = [0.12,0.25,0.4,0.8,0.18,0.32][k%6]
        ds = step*(rng.normal(size=(n,2,8))+1j*rng.normal(size=(n,2,8)))
        ab = np.ascontiguousarray(DATA + np.eye(8)*ds[...,None,:])
        if k>=12:
            idx=rng.permutation(4)
            mask=rng.integers(0,2,4)
            order=np.r_[idx+4*mask,idx+4*(1-mask)]
            q=np.r_[np.ones(4),np.ones(4)-2*mask]
            xs=np.ascontiguousarray(pts[:,order][:,:,order]*q[:,None]*q[None,:])
            a=np.diag(np.diag(DATA)[order])
            ab[:,0]=a
            ab[:,1]+=0.5*(a-DATA)
        cost = np.zeros(n,dtype=np.int32)
        stepper = run if k<12 else dll.cross_diag
        stepper(n,4,xs.ctypes.data,DATA.ctypes.data,ab.ctypes.data,cost.ctypes.data,1000)
        z = new_points(select(xs[cost>0]),pts)
        accepted = []
        for x in z:
            try:
                a = polish(x)
                if np.isfinite(a).all() and np.max(abs(a-x))<1e-4:
                    accepted.append(a)
            except (np.linalg.LinAlgError,ValueError,OverflowError):
                pass
        if accepted:
            fresh = new_points(select(np.array(accepted)),pts)
            pts = np.concatenate((pts,fresh))
        print(k+1,"returned",int((cost>0).sum()),"proposed",len(z),
              "added",len(pts)-n,"seconds",time.perf_counter()-start)
        report(pts)
        np.save(FOLDER/("orbit-%d.npy"%(k+1)),pts)
    print("wall seconds",time.perf_counter()-start,"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 24)

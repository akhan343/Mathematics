"""Fit missing opposite limits and continue to the archived data.
All discovery operations are numerical. Use extend.py for acceptance.
"""
import ctypes as ct
from pathlib import Path
import platform
import resource
import subprocess
import sys
from time import perf_counter

import numpy as np
from scipy.spatial import cKDTree
from discover import refine
from limit_newton import rot
from verify import check, exact


def run():
    start=perf_counter()
    path=Path("build/outward.so")
    flags = (["-mcpu=native", "-dynamiclib"] if sys.platform == "darwin" else
             ["-march=native", "-shared", "-fPIC", "-pthread"])
    subprocess.run(["clang++", "-O3", "-std=c++17", "-ffast-math",
                    "-fno-finite-math-only", *flags, "code/outward.cpp",
                    "-o", str(path)], check=True)
    call=ct.CDLL(str(path.resolve())).outward
    call.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_double]
    call.restype=None
    data=np.load("build/limit-newton.npz")
    a=np.load("build/data/rank4.npz")
    b=np.load("certificates/expanded.npz")
    U=np.ascontiguousarray(data["U"].ravel())
    assert U.shape==(64,) and U.dtype==np.complex128
    assert np.array_equal(U,a["U"]) and np.array_equal(U,b["U"])
    u=exact(U)
    X=np.vstack([a["roots"],b["roots"]])
    project=lambda x:x[:,:4].copy().view(float)
    tree=cKDTree(project(X))
    power, cap, jobs=13,1100,5
    limits = -rot(data["y"]).reshape(-1,64)
    assert limits.shape[1]==64 and limits.dtype==np.complex128
    print(platform.platform(),"Python",platform.python_version(),"numpy",np.__version__,flush=True)
    print("binary64, deterministic, cap",cap,"jobs",jobs,"power",power)
    new=[]
    paths=[(len(limits)-int(data['direct']), 0.)]
    paths.extend((len(limits),t) for t in (.83,-.91,.39,-.36,1.33,2.05,-1.71,0.,-.16))
    for count,bend in paths:
        v=np.ascontiguousarray(limits[len(limits)-count:]).copy()
        costs=np.empty(count,dtype=np.int32)
        call(count,jobs,v.ctypes.data,U.ctypes.data,costs.ctypes.data,power,cap,bend)
        good=v[costs>0]
        d,m=tree.query(project(good),p=np.inf)
        target=np.flatnonzero(d>0.00001*(1+abs(good).max(axis=1)))
        fail=0
        for j in target:
            try:
                r=refine(8,U,good[j])
                if not np.isfinite(r).all(): continue
                tol=1.e-8*(1+abs(r).max())
                if tree.query(project(r[None]),p=np.inf)[0][0]<tol:continue
                if any(max(abs(r-x))<tol for x in new): continue
                radius=check(8,u,r,None)
            except (ArithmeticError,ValueError,np.linalg.LinAlgError):
                fail+=1
                continue
            new.append(r)
            print("candidate",j,"radius",radius,"norm",max(abs(r)))
        print("bend",bend,"attempts",count,"returned",len(good),"proposals",len(target),
              "validation failures",fail,"cumulative additions",len(new),
              "seconds",perf_counter()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        np.savez("build/returned.npz",U=U,roots=np.vstack([b["roots"], np.array(new).reshape(-1,64)]))


if __name__=="__main__":
    run()

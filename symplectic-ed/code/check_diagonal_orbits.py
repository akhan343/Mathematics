"""Certify disjoint regular orbits which meet neither a cut nor a signed transpose.
Uses the dyadic contractor from verify.py, without any continuation library.
"""
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
from pathlib import Path
import platform
import resource
import sys
import time
import flint
import numpy as np
from verify import check, exact, separate

FILE = Path(__file__).resolve().parents[1]/"certificates"/"diagonal-orbits.npz"


def require(t, reason):
    if not t:
        raise ArithmeticError(reason)


def conjugations():
    for q in product((1,-1),repeat=4):
        s = [1,*q[:3]]
        signs = np.array(s+[a*q[3] for a in s])
        yield np.outer(signs,signs)


def separated(a,b,r):
    av = np.ascontiguousarray(a,dtype=np.complex128).view(np.float64).ravel()
    bv = np.ascontiguousarray(b,dtype=np.complex128).view(np.float64).ravel()
    k = np.argmax(abs(av-bv))
    return abs(Fraction(float(av[k]))-Fraction(float(bv[k]))) > r


def run(path):
    start = time.perf_counter()
    print(platform.platform(),"Python",platform.python_version(),"NumPy",np.__version__,
          "python-flint",flint.__version__)
    print("exact dyadic proof, binary64 inverse proposals, no random parameters")
    print("sha256",hashlib.sha256(path.read_bytes()).hexdigest())
    archive = np.load(path,allow_pickle=False)
    d, xs, ids = (archive[k] for k in ("diagonal","centers","stabilizers"))
    require(xs.shape==(len(ids),8,8) and d.shape==(8,), "dimensions")
    require(xs.dtype==d.dtype==np.complex128 and np.isfinite(xs).all()
            and np.isfinite(d).all() and ids.dtype==np.uint8, "input")
    u = exact(np.diag(d).reshape(64))
    print("diagonal, common denominator then real and imaginary numerators",u)
    print("representatives",len(xs),flush=True)
    signs = list(conjugations())
    boxes, counts = [], Counter()
    radii = []
    for x, tag in zip(xs,ids):
        x = np.ascontiguousarray(x)
        r = check(8,u,x.reshape(-1),None)
        radii.append(r)
        # A nonzero entry in each of the first pair's three off-diagonal
        # blocks precludes every proper cut. Pick a real or imaginary part.
        for j in range(1,4):
            a = x[np.ix_([0,4],[j,j+4])]
            require(separated(a,np.zeros_like(a),r), "cut")
        for s in signs:
            require(separated(x,s*x.T,2*r), "signed transpose")
        tag = int(tag)
        if tag:
            require(tag < 16 and tag%2==1, "stabilizer type")
            require(np.array_equal(signs[tag]*x,x), "fixed center")
        counts[tag]+=1
        # A nonidentity stabilizer here has opposite signs on paired entries.
        # Its two cosets in each sign pair have one paired representative.
        for s in (signs if tag==0 else signs[::2]):
            for y in (x,x.T):
                v = np.ascontiguousarray(y*s).view(np.float64).ravel()
                z = Fraction(float(v[0]))
                boxes.append((z-r,z+r,v,r))
    separate(boxes)
    print("stabilizer counts by tag",dict(sorted(counts.items())))
    print("representative radii",min(radii),max(radii))
    print("separated regular points outside cuts and all signed transposes",len(boxes))
    print("seconds",time.perf_counter()-start,"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    return counts, len(boxes)


if __name__=="__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else FILE)

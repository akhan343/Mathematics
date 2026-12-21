"""Discover a univariate representation at one normalized rational datum.

Run --write to regenerate the candidate residues. The separate checker is exact.
"""
from pathlib import Path
from fractions import Fraction
import json
import platform
import resource
import sys
import time
import mpmath as mp
import numpy as np

OUT = Path(__file__).resolve().parents[1] / "certificates" / "diagonal.json"
DATA = [[1, 0, 1, 2], [0, 1, -1, 1], [1, -1, 2, -1], [2, 2, 1, 2]]
SEED = 190324
BATCH = 128
DIGITS = 480


def guess(pilot=False):
    """Newton discovery in split coordinates using all sixteen entries."""
    rng = np.random.Generator(np.random.PCG64(SEED))
    Q = np.eye(4)[[2, 3, 0, 1]]
    D = np.diag([1, 1, -1, -1])
    J, U = D@Q, np.array(DATA)
    if pilot:
        U[2:] = [[2, 1, 1, -2], [1, -1, 1, 3]]
    basis = np.eye(16).reshape(16, 4, 4)
    tr = lambda a: a.swapaxes(-1, -2)

    def residual(x):
        R = tr(U-x)@Q@x@D
        return tr(x)@J@x-J+R+tr(R)

    def deriv(x, y):
        r = tr(U-x)@Q@y@D-tr(y)@Q@x@D
        return tr(y)@J@x + tr(x)@J@y+r+tr(r)

    roots = []
    for batch in range(100 if pilot else 28):
        shape = (BATCH, 4, 4)
        x = rng.normal(size=shape)+1j*rng.normal(size=shape)
        if not pilot:
            x *= (1, 2, 5, .6)[batch % 4]
        for _ in range(32 if pilot else 26):
            mat = deriv(x[:, None], basis).reshape(BATCH, 16, 16)
            step = np.linalg.solve(tr(mat), residual(x).reshape(BATCH, 16, 1))
            x -= step.reshape(shape)
        valid = x[np.max(abs(residual(x)), axis=(1, 2)) < 1e-9]
        for y in valid if pilot else [*valid, *valid.conj()]:
            if all(abs(y[0, 0]-z[0, 0]) > 1e-6 for z in roots):
                roots.append(y)
        if len(roots) == 24:
            break
    print("starts", (batch+1)*BATCH, "distinct candidates", len(roots), flush=True)
    if not pilot:
        assert len(roots) == 24
    return roots

def refine(root):
    U = mp.matrix(DATA)
    Q = mp.matrix([[int(i == (j+2)%4) for j in range(4)] for i in range(4)])
    D = mp.diag([1, 1, -1, -1])
    J = D*Q
    x = mp.matrix(root.tolist())

    def residual():
        R = (U-x).T*Q*x*D
        return x.T*J*x-J+R+R.T

    def vec(a):
        return mp.matrix([a[i, j] for i, j in np.ndindex(4, 4)])

    for _ in range(8):
        f = residual()
        if max(abs(t) for t in f) < mp.mpf('1e-425'):
            break
        L, H, G = x.T*J, (U-x).T*Q, Q*x*D
        jac = mp.matrix(16)
        for k, l in np.ndindex(4, 4):
            n = 4*k+l
            for i in range(4):
                jac[4*i+l, n] += L[i, k]+H[i, k]*D[l, l]-G[k, i]
                jac[4*l+i, n] += -L[i, k]+H[i, k]*D[l, l]-G[k, i]
        dx = mp.lu_solve(jac, vec(f))
        x -= mp.matrix([[dx[4*i+j] for j in range(4)] for i in range(4)])
    assert max(abs(t) for t in residual()) < mp.mpf("1e-425")
    return [4*x[i,j]-int(i == j) for i,j in np.ndindex(2,2)]


def rational(z):
    dec = mp.nstr(mp.re(z), 415)
    q = Fraction(dec).limit_denominator(10**160)
    assert abs(z - mp.mpf(q.numerator)/q.denominator) < mp.mpf('1e-360')
    return str(q)


def polynomial(zs):
    p = [mp.mpf(1)]
    for z in zs:
        p = [a-z*b for a, b in zip([0]+p, p+[0])]
    return p


def recover(roots):
    # Interpolate P' C_ij modulo P. This avoids the large inverse discriminant.
    data = [refine(x) for x in roots]
    z = [y[0] for y in data]
    p = polynomial(z)
    lagrange = [polynomial(z[:i]+z[i+1:]) for i in range(len(z))]
    residues = [[rational(sum(row[j]*q[k] for row,q in zip(data,lagrange)))
                 for k in range(24)] for j in range(1,4)]
    return {"data": DATA, "polynomial": list(map(rational,p)), "weighted": residues}


if __name__ == "__main__":
    start = time.perf_counter()
    mp.mp.dps = DIGITS
    print("python", platform.python_version(), "numpy", np.__version__, "mpmath", mp.__version__,
          "seed", SEED, "refinement digits", 0 if "--pilot" in sys.argv else DIGITS, flush=True)
    if "--pilot" in sys.argv:
        guess(pilot=True)
        print("pilot, binary64 only, uncertified, seconds", time.perf_counter()-start,
              "peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        raise SystemExit(0)
    result = recover(guess())
    raw = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if "--write" in sys.argv:
        OUT.write_text(raw)
    else:
        assert OUT.read_text() == raw
    print("diagonal candidate regenerated", len(raw), "bytes, seconds", time.perf_counter()-start,
          "peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

"""Probe the linear test on approximate rank-four pole directions.

Run after inward.py. This is a binary64 diagnostic, not a count or
a certificate of the existence, rank or liftability of any direction.
"""
from collections import Counter
import platform
import resource
from time import perf_counter

import numpy as np
from limit_newton import I, sharp, rot, kernel, linear


def trans(a):
    return a.swapaxes(-1, -2)


def norm(a):
    return np.linalg.norm(a, axis=(-1, -2))


def side(y):
    m = sharp(y) @ rot(y)
    return np.concatenate((sharp(y) @ y, m-sharp(m)), axis=-2)


def cone(y):
    return np.concatenate((side(y), side(trans(y))), axis=-2)


def derivative(y, h):
    # Polarization is exact in exact arithmetic.
    return ((cone(y[:, None]+h[None])-cone(y[:, None]-h[None]))/2).reshape(len(y), 32, -1)


def extra(y, u):
    b = sharp(y) @ u - sharp(u) @ y
    return np.concatenate((0*y, b), axis=-2)


def ranks(a, tol):
    return np.sum(np.linalg.svd(a, compute_uv=False)>tol, axis=-1)


def sample(tol, y, h, u):
    j = derivative(y, h)
    gram = np.vstack([I, 0*I, I, 0*I])
    g = np.broadcast_to(gram.reshape(1, 1, -1), (len(y), 1, 256))
    b = np.concatenate((extra(y, u), extra(trans(y), u.T)), axis=-2).reshape(len(y), 1, 256)
    gj = np.concatenate((j, g), axis=1)
    bj = np.concatenate((j, b), axis=1)
    all_cols = np.concatenate((gj, b), axis=1)
    return Counter(zip(*[list(map(int, ranks(a, tol))) for a in
                         (y, y@trans(y), trans(y)@y, j, gj, bj, all_cols)]))


def main():
    start = perf_counter()
    print(platform.platform(), "Python", platform.python_version(), "NumPy", np.__version__)
    print("complex128 deterministic, no random seed, no certificates")
    data = np.load("build/inward.npz")
    u = data["U"].reshape(8, 8)
    x = data["out"]
    h = kernel(u)
    a = x[3].reshape(-1, 8, 8)
    b = x[2].reshape(-1, 8, 8)
    f = (norm(a)>norm(b)*1.7) & (norm(a)<norm(b)*2.3)
    w = -rot(a[f][::10])/16
    print("input", len(a), "ratio filter", int(f.sum()), "stride 10", len(w), flush=True)
    y = w/norm(w)[:, None, None]
    basis = h.reshape(32, 64)
    y = (y.reshape(-1, 64)@basis.conj().T@basis).reshape(-1, 8, 8)
    gauge = (y.reshape(-1, 64).conj()@basis.T)[:, :, None]
    for i in range(9):
        jac = np.concatenate((derivative(y, h), gauge), axis=-1)
        rhs = np.column_stack((cone(y).reshape(len(y), -1), np.zeros(len(y))))
        step = (rhs[:, None]@np.linalg.pinv(jac, rcond=1.e-7))[:, 0]
        y -= (step@basis).reshape(-1, 8, 8)
        print("step", i+1, "residual quantiles", np.quantile(norm(cone(y)), [0, .5, 1]), flush=True)
    y = y[(norm(cone(y))<1.e-10) & (norm(linear(y, u))<1.e-9)]
    print("small residuals", len(y), "including repeats")
    print("ranks Y, YY^t, Y^tY, J, [J,G], [J,B], [J,G,B]")
    for tol in [1.e-6, 1.e-7, 1.e-8]:
        print("absolute cutoff", tol, sample(tol, y, h, u), flush=True)
    print("wall seconds", perf_counter()-start, "maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

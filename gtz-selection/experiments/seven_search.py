"""Floating point exploration of all signed circle maps, with exact retests.

Uses C++20 for derivatives, NumPy for sampling and SciPy SLSQP for optimization.
This does not prove any infeasibility statements.
"""

import ctypes
import os
import runpy
import subprocess
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import minimize

here = Path(__file__).resolve().parent
p = runpy.run_path(str(here / "seven.py"))
v = p["cycles"]
words = np.array(
    [
        i
        for label in ["PENTA", "HEXA"]
        for cyc in v[label]
        for coeff, term in cyc
        for i in (coeff, *term)
    ],
    dtype=np.int32,
)


def score_lookup(chart, points):
    key, F, A, free, omitted, E, twist = chart
    R = np.empty((15, len(points)))
    for e, b in E.items():
        R[e] = np.cos(sum(points[:, i] * a for i, a in enumerate(b))) * (
            -1 if e in twist else 1
        )
    for j, e in enumerate(omitted):
        R[e] = points[:, len(free) + j]
    d = np.delete(np.stack(list(p["dets"](R))), F, axis=0).max(0)
    f, h = v["polynomials"](R)
    f = np.array(f)
    h = np.array(h) * 0.5
    sgn = np.where(f.sum(0) < 0, -1, 1)
    m = sgn / np.sqrt((f * f + h * h).sum(0) + 1.0e-22)
    f *= m
    h *= m
    S = f.sum(0)
    L = h[0] ** 2 + f[0] * np.sum(f[1:] * R[:5] ** 2, 0)
    u = np.maximum(0, (f + h).max(0))
    return d, np.min(f, axis=0), L - u * u, S**2 - 16 * L, sgn


def oracle(chart, fn):
    key, F, A, free, omitted, E, twist = chart
    V = np.zeros((15, 8), dtype=np.int32)
    for e, b in E.items():
        V[e, : len(b)] = b
        V[e, -1] = -1 if e in twist else 1
    for j, e in enumerate(omitted):
        V[e, len(free) + j] = 1
    fs = np.array(
        [x for i, t in enumerate(p["faces"]) if i not in F for x in t], dtype=np.int32
    )
    args = (words.ctypes.data, V.ctypes.data, fs.ctypes.data)

    def score(x, sign):
        # Keep every array owning a raw pointer alive through the call.
        assert V.size == 120 and fs.size == 36
        z = np.ascontiguousarray(x, dtype=np.float64)
        val = np.empty((26, 8), dtype=np.float64)
        fn(*args, z.ctypes.data, sign, val.ctypes.data)
        return val

    return score


def exact_point(chart, x):
    k = len(chart[3])
    z = [
        Q(float(np.tan(y / 2) if i < k else y)).limit_denominator(10**10)
        for i, y in enumerate(x)
    ]
    return z, p["test"](p["evaluate"](chart, z))


def run(args, fn):
    rng = np.random.default_rng(args.seed)
    total = 0
    successes = 0
    feasible = 0
    best = -np.inf
    print("settings", args, flush=True)
    for i, chart in enumerate(p["charts"]()):
        if not (args.start <= i < args.end):
            continue
        pts = rng.uniform(-np.pi, np.pi, (args.samples, 7))
        k = len(chart[3])
        pts[: args.samples // 2, k:] *= 0.32
        d, x, y, g, s = score_lookup(chart, pts)
        score = oracle(chart, fn)
        # Compare values to the independent array implementation.
        z = score(pts[0], s[0])[:, 0]
        if not np.allclose(
            [z[0], min(z[1:7]), min(z[7:13]), -min(z[13:25])],
            [g[0], x[0], y[0], d[0]],
            rtol=1e-7,
            atol=1e-9,
        ):
            raise ValueError(chart[0])
        if i % 37 == 0:
            grad = score(pts[0], s[0])[:, 1:]
            for j, e in enumerate(np.eye(7) * 1.0e-6):
                check = (
                    score(pts[0] + e, s[0])[:, 0] - score(pts[0] - e, s[0])[:, 0]
                ) / 2.0e-6
                if not np.allclose(grad[:, j], check, rtol=1e-5, atol=1.0e-6):
                    raise ValueError("gradient")
        vals = np.minimum.reduce([-d, x, 2 * y, 0.08 * g])
        starts = np.argsort(-vals)[: args.starts]
        penalty = np.ones(25)
        if args.mass:
            penalty[13:] = 0.0
        for j in starts:
            total += 1
            sign = int(s[j])

            def table(x):
                a = score(x[:7], sign)[:25].copy()
                a[0] *= 0.08
                a[7:13] *= 2
                a[:, 0] -= penalty * x[7]
                return a

            result = minimize(
                lambda x: -x[-1],
                np.r_[pts[j], vals[j]],
                jac=lambda x: np.array([0.0] * 7 + [-1.0]),
                method="SLSQP",
                constraints=dict(
                    type="ineq",
                    fun=lambda x: table(x)[:, 0],
                    jac=lambda x: np.c_[table(x)[:, 1:], -penalty],
                ),
                options=dict(maxiter=args.iters, ftol=1.0e-11),
                bounds=[(-5, 5)] * 7 + [(-10, 1)],
            )
            successes += int(result.success)
            Y = result.x[:7]
            z = score(Y, sign)
            margin = min(
                z[0, 0] * 0.08,
                min(z[1:7, 0]),
                2 * min(z[7:13, 0]),
                min(z[13:25, 0])
                if not args.mass
                else (1 if min(z[13:25, 0]) >= -1.0e-9 else -10),
            )
            if margin > -1.0e-7:
                feasible += 1
            if margin > best or margin > 1.0e-10:
                point, hit = exact_point(chart, Y)
                best = max(best, margin)
                print(
                    "trial",
                    total,
                    "chart",
                    chart[0],
                    "slack",
                    float(margin),
                    "raw scale",
                    float(z[-1, 0]),
                    "exact test",
                    hit,
                    *map(str, point),
                    flush=True,
                )
                if hit:
                    raise RuntimeError("strict hit requires independent certification")
    print(
        "trials",
        total,
        "solver success",
        successes,
        "slack above -1e-7",
        feasible,
        "largest observed",
        float(best),
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    for k, l in [
        ("start", 0),
        ("end", 570),
        ("samples", 4096),
        ("starts", 6),
        ("seed", 462446),
        ("iters", 120),
    ]:
        a.add_argument("--" + k, type=int, default=l)
    a.add_argument(
        "--mass",
        action="store_true",
        help="Allow more zero principal determinants. Optimize the other inequalities only.",
    )
    args = a.parse_args()
    with TemporaryDirectory() as tmp:
        lib = Path(tmp) / "scores.so"
        subprocess.run(
            [
                os.getenv("CXX", "c++"),
                "-std=c++20",
                "-O3",
                "-shared",
                "-fPIC",
                str(here / "seven_opt.cpp"),
                "-o",
                str(lib),
            ],
            check=True,
        )
        fn = ctypes.CDLL(str(lib)).scores
        fn.restype = None
        fn.argtypes = [ctypes.c_void_p] * 4 + [ctypes.c_int, ctypes.c_void_p]
        run(args, fn)

"""Exploratory inward continuation from the archived small ranks.

A threshold on a singular value or a residual is not a certificate.
The number of curves reaching each step includes repeats and switches.
"""

import platform
import resource
import time

import numpy as np
from discover import Equations


def test(m):
    stamp = time.monotonic()
    data = np.load(f"build/data/rank{m}.npz")
    print("rank", m, "input", len(data["roots"]), flush=True)
    U = data["U"].reshape(2*m, 2*m)
    x = data["roots"]
    engine = Equations(2*m)
    for k in range(1, 10):
        end = U / (2**k)
        answers = []
        for w in x:
            y = engine.track(w, [end*2, end])
            if y is None or not np.isfinite(y).all():
                continue
            F, _ = engine.full(y, end)
            if np.max(np.abs(F)) <= 1e-6:
                answers.append(y)
        if not answers:
            break
        print("exponent", k, "retained", len(answers), flush=True)
        x = np.array(answers)
        if k not in (4, 9):
            continue
        distinct = []
        for y in x:
            if all(np.max(abs(y-b)) >= 1e-6*(1+np.max(abs(b))) for b in distinct):
                distinct.append(y)
        Y = np.array(distinct).reshape(-1, 2*m, 2*m)
        F = np.sum((Y-end)**2, axis=(1, 2))
        sv = np.linalg.svd(Y, compute_uv=False)
        print("after clustering", len(Y), "largest norm", sv.max())
        print("within 0.2 of a level",
              [(j, int(sum(abs(F-j) < .2))) for j in range(-2*m, 2*m+1, 4)])
        print("histogram of # singular values > 4",
              np.bincount(np.sum(sv > 4, axis=1)))
    print("seconds", time.monotonic()-stamp, "maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, flush=True)


if __name__ == "__main__":
    print("Python", platform.python_version(), "NumPy", np.__version__,
          "complex128, no random seed, no certificates")
    for m in (1, 2, 3):
        test(m)

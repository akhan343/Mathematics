"""Numerical minimax exploration of the two-family exchange criterion (rank 2).

This is a discovery script, not a certificate. Requires NumPy and SciPy.
"""

from itertools import combinations
import argparse
import numpy as np
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation

ix = np.array(list(combinations(range(3), 2)))
ii, jj = np.repeat(np.arange(3), 3), np.tile(np.arange(3), 3)


def problem(z):
    # The two weighted three-row frames are the first two columns
    # of rotations. The last logit is fixed to remove the common shift.
    p = np.exp(np.r_[z[6:11], 0])
    p /= p.sum()
    w = Rotation.from_rotvec(z[:6].reshape(2, 3)).as_matrix()[:, :, :2]
    u, v = w / np.sqrt(p.reshape(2, 3, 1))
    return u, v, np.diag(z[11:13])


def scores(z):
    u, v, c = problem(z)
    blocks = np.zeros((9, 3, 3))
    blocks[:, :2, 0] = u[ii]
    blocks[:, 2, 1:] = v[jj]
    blocks[:, :2, 1:] = -c
    full = np.zeros((9, 4, 4))
    full[:, :2, :2] = u[ix[ii]].transpose(0, 2, 1)
    full[:, 2:, 2:] = v[ix[jj]]
    full[:, :2, 2:] = -c
    return np.r_[
        z[11],
        np.linalg.svd(blocks, compute_uv=False)[:, -1],
        np.linalg.svd(full, compute_uv=False)[:, -1],
    ]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--trials", type=int, default=144)
    p.add_argument("--seed", type=int, default=181201)
    args = p.parse_args()
    rng = np.random.default_rng(args.seed)
    bounds = (
        [(-7.0, 7.0)] * 6 + [(-5.0, 5.0)] * 5 + [(0.0, 1.0), (1.0, 12.0), (0.0, 20.0)]
    )
    best = np.inf
    successes = 0
    for j in range(args.trials):
        z = np.r_[
            rng.normal(size=6) * 1.4,
            rng.normal(size=5),
            rng.uniform(),
            rng.uniform(1.0, 6.0),
        ]
        x = np.r_[z, max(scores(z))]
        run = minimize(
            lambda y: y[-1],
            x,
            method="SLSQP",
            bounds=bounds,
            constraints={"type": "ineq", "fun": lambda y: y[-1] - scores(y)},
            options={"maxiter": 180, "ftol": 1e-10},
        )
        val = scores(run.x).max()
        successes += int(run.success)
        if val < best:
            best = val
            print(
                "trial",
                j,
                "maximum of all 19 floors",
                repr(float(best)),
                "singular parameters",
                run.x[-3:-1].tolist(),
                flush=True,
            )
            print("parameters", run.x[:-1].tolist(), flush=True)
    print(
        "trials",
        args.trials,
        "seed",
        args.seed,
        "solver successes",
        successes,
        "best recomputed floor",
        repr(float(best)),
    )
    print("Floating point only. No certificate.")


if __name__ == "__main__":
    main()

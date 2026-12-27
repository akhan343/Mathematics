"""Multistart minimax search with several shared real coordinates.

For blocks of sizes m_j and private ranks q_j use observations
B_j y_j + A_j x, with p coordinates in x. A full basis must contain
at least q_j rows of each block. If all blocks coincide, enumerate just
one representative of each orbit of block permutations. We also try
positive row weights, tied across corresponding rows in identical blocks.

The fixed identity minors provide a chart of full-rank matrices. Bounded
coordinates and positive weights search only a portion of this chart.
The SLSQP solver uses the gradient for a simple least eigenvalue. At ties
this is a heuristic. Every reported score uses a second QR/SVD evaluation,
still floating point. Values below one would require exact certification.

Run python block2_search.py for the default 550 symmetric and 396
asymmetric runs. Use --starts 1 for a smoke test.
"""
import argparse
from functools import lru_cache
from itertools import combinations

import numpy as np
from scipy.optimize import minimize


def patterns(m, q, p, same):
    offsets = np.cumsum((0,) + m)

    def generate(j, left, previous):
        if j == len(m):
            if left == 0:
                yield ()
            return
        lower = len(previous) - q[j] if same and previous else 0
        for k in range(lower, min(left, m[j] - q[j]) + 1):
            if same and k * (len(m) - j) > left:
                break
            for local in combinations(range(m[j]), q[j] + k):
                if same and len(local) == len(previous) and local < previous:
                    continue
                rows = tuple(offsets[j] + i for i in local)
                for tail in generate(j + 1, left - k, local):
                    yield rows + tail

    return np.array(list(generate(0, p, ())))


@lru_cache(maxsize=32)
def chart(m, q, p, same):
    """Indices of the entries to optimize, including shared parameters."""
    n, r = sum(m), sum(q) + p
    sets = patterns(m, q, p, same)
    mask = np.eye(n)[sets].sum(1)
    matrix = np.zeros((n, r))
    free = np.zeros_like(matrix, dtype=bool)
    base = col = pos = 0
    for size, rank in zip(m, q):
        matrix[base:base + rank, col:col + rank] = np.eye(rank)
        free[base + rank:base + size, col:col + rank] = True
        count = min(p - pos, size - rank)
        start = base + rank
        matrix[start:start + count, r - p + pos:r - p + pos + count] = np.eye(count)
        free[start + count:base + size, -p:] = True
        if not same:
            pos += count
        base += size
        col += rank
    copies = len(m) if same else 1
    indices = np.flatnonzero(free).reshape(copies, -1).T
    return sets, mask, matrix, indices


def optimize(seed, m, q, p, same, weighted):
    n, r = sum(m), sum(q) + p
    copies = len(m) if same else 1
    rng = np.random.default_rng(seed)
    sets, mask, base, indices = chart(m, q, p, same)
    d = len(indices)
    e = n // copies if weighted else 0
    x0 = np.r_[rng.normal(size=d), np.zeros(e)]

    def unpack(z):
        a = base.copy()
        a.ravel()[indices] = z[:d, None]
        w = np.tile(z[d:d + e], copies) if weighted else np.zeros(n)
        w = np.exp(w)
        w /= w.sum()
        return a, w

    @lru_cache(maxsize=1)
    def evaluate(key):
        a, w = unpack(np.array(key))
        factor = np.linalg.inv(np.linalg.cholesky(a.T @ (w[:, None] * a)))
        selected = (a @ factor.T)[sets]
        eig, vec = np.linalg.eigh(selected.transpose(0, 2, 1) @ selected)
        val = eig[:, 0]
        v = vec[:, :, 0] @ factor
        y = v @ a.T
        gradient = ((mask - val[:, None] * w) * y)[:, :, None] * (2 * v[:, None, :])
        jac = gradient.reshape(len(sets), n * r)[:, indices].sum(2)
        if weighted:
            gw = (-val[:, None] * w * (y**2 - 1)).reshape(len(sets), copies, e).sum(1)
            jac = np.concatenate([jac, gw], axis=1)
        return val, jac

    def score(z):
        a, w = unpack(z)
        h = np.linalg.qr(a * np.sqrt(w[:, None]))[0] / np.sqrt(w[:, None])
        return np.max(np.linalg.svd(h[sets], compute_uv=False)[:, -1]**2)

    if seed == 0:
        direction = rng.normal(size=x0.size)
        _, jac = evaluate(tuple(x0))
        t = 1.e-6
        delta = (evaluate(tuple(x0 + t * direction))[0] -
                 evaluate(tuple(x0 - t * direction))[0]) / (2 * t)
        np.testing.assert_allclose(jac @ direction, delta, atol=1.e-4)

    def constraint(z):
        return z[-1] - evaluate(tuple(z[:-1]))[0]

    def derivative(z):
        return np.column_stack([-evaluate(tuple(z[:-1]))[1], np.ones(len(sets))])

    wmax = 5 if same else 4
    res = minimize(
        lambda z: z[-1], np.r_[x0, score(x0)], method='SLSQP',
        jac=lambda z: np.r_[np.zeros_like(x0), 1],
        constraints=[dict(type='ineq', fun=constraint, jac=derivative)],
        bounds=[(-6, 6)] * d + [(-wmax, wmax)] * e + [(0, n)],
        options=dict(maxiter=120 if same else 180, ftol=1.e-11 if same else 1.e-10))
    z = res.x[:-1]
    return score(z), res.success, *unpack(z)


def cases():
    for m, q, p, b in [
        (4, 1, 2, 2), (4, 1, 2, 3), (4, 1, 2, 4), (5, 1, 2, 2),
        (5, 2, 2, 2), (6, 2, 2, 2), (4, 1, 3, 2), (4, 1, 3, 3),
        (5, 2, 3, 2), (6, 3, 2, 2), (6, 2, 3, 2)
    ]:
        yield (m,) * b, (q,) * b, p, True
    for m, q, p in [
        ([3] * 3, [1] * 3, 2), ([4, 3, 3], [1] * 3, 2),
        ([4, 4, 3], [1] * 3, 2), ([3] * 4, [1] * 4, 2),
        ([4] * 3, [1] * 3, 2), ([4] * 3, [1] * 3, 3),
        ([5, 5], [2, 1], 2), ([5, 6], [2, 2], 2),
        ([5, 6], [1, 1], 3), ([6, 6], [2, 2], 2), ([6, 6], [2, 1], 3)
    ]:
        yield tuple(m), tuple(q), p, False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--starts', type=int)
    args = parser.parse_args()
    for number, (m, q, p, same) in enumerate(cases()):
        for weighted in [False, True]:
            starts = args.starts or (25 if same else 18)
            values = []
            successes = 0
            for seed in range(starts):
                val, ok, a, w = optimize(seed, m, q, p, same, weighted)
                if val < 1 - 1.e-7:
                    filename = f'block2-candidate-{number}-{weighted}-{seed}.npz'
                    np.savez(filename, A=a, w=w)
                    print('candidate requiring exact verification', filename, val)
                successes += int(ok)
                values.append(val)
            near = sum(abs(v - 1) < 1.e-6 for v in values)
            count = len(chart(m, q, p, same)[0])
            print(f'm={m} q={q} p={p} identical={same} weighted={weighted} '
                  f'sets={count} starts={starts} success={successes} '
                  f'min={min(values):.12g} median={np.median(values):.8g} '
                  f'near_one={near}', flush=True)


if __name__ == '__main__':
    main()

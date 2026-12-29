"""Probes of real hyperplane restrictions and codimension-one output projections.

Heuristic evidence only. Each projection may mix all twelve coordinates, outside
the certified obstruction to keeping three complete Hopf blocks.
"""
from pathlib import Path
import argparse
import json

import numpy as np
from scipy.linalg import null_space

from search_direct import normalize, step


def project(a, h, d):
    v = null_space(h[None])
    u = null_space(d.ravel()[None])
    z = (u.T @ a.reshape(12, 64)).reshape(11, 8, 8)
    y = (v.T @ z @ v).reshape(11, 49)
    return np.linalg.svd(y, full_matrices=False)[2].reshape(11, 7, 7)


def directions(rng, tries):
    one = np.eye(8)
    for i in range(tries):
        h = rng.standard_normal(8)
        d = rng.standard_normal((4, 3))
        kind = i % 8
        if kind < 4:
            h = [one[0], one[0]+one[4], one[0]+one[5], one[0]-one[4]][kind]
        if kind in (0, 1, 4):
            d[:, 1:] = 0
            name = 'parallel'
        elif kind in (2, 5):
            d[:, 2] = 0
            name = 'planar'
        elif kind == 3:
            d[2:] = 0
            name = 'two_blocks'
        elif kind == 6:
            d = rng.choice([-1., 0., 1.], size=(4, 3))
            if np.linalg.norm(d) == 0:
                d[0, 0] = 1.
            name = 'discrete'
        else:
            name = 'random'
        yield name, h, d


def search(a, args):
    rng = np.random.default_rng(args.seed)
    scores = {}
    for kind, h, d in directions(rng, args.trials):
        z = project(a, h, d)
        x = normalize(rng.standard_normal((args.starts, 7)))
        y = normalize(rng.standard_normal((args.starts, 7)))
        f = step(z, x, y, steps=args.steps)[0]
        s = [(f < 1.e-8).mean(), f.min(), np.median(f)]
        scores.setdefault(kind, []).append(s)
        if s[1] > 1.e-8:
            x = normalize(rng.standard_normal((1024, 7)))
            y = normalize(rng.standard_normal((1024, 7)))
            f = step(z, x, y, steps=80, terminate=True)[0]
            if f.min() > 1.e-8:
                print('Requires further analysis', h, d, f.min(), flush=True)
    for kind, s in scores.items():
        print(kind, len(s), 'success fractions min / mean / max',
              np.min(s, axis=0)[0], np.mean(s, axis=0)[0], np.max(s, axis=0)[0],
              'largest observed minimum and median', *np.max(s, axis=0)[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=12000)
    parser.add_argument('--starts', type=int, default=32)
    parser.add_argument('--steps', type=int, default=28)
    parser.add_argument('--seed', type=int, default=190712)
    args = parser.parse_args()
    print(args, flush=True)
    data = json.loads((Path(__file__).parent.parent/'certificates/hopf.json').read_text())
    search(np.asarray(data['A'], dtype=float), args)
    print('Success here means a small polar residual was found.')


if __name__ == '__main__':
    main()

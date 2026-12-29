"""Numerical search over equivariant maps with one scalar, five complex outputs.

Input has rotation weights 0,1,2,3. The output weights are 0,1,2,3,4,6.
A small residual is a numerical indication of a collision. The universal
lower bound is proved separately, in FR11.Rotation.
"""
import argparse

import numpy as np

from search_direct import normalize, probe, step


P = np.eye(7, dtype=complex)
t, a, b, c = P[0], P[1]+1j*P[2], P[3]+1j*P[4], P[5]+1j*P[6]


def f(x, y):
    return np.outer(x, y) + np.outer(y, x)


q0 = np.array([f(t, t), f(a, a.conj()), f(b, b.conj()), f(c, c.conj())]).real
Q = [np.array([f(t, a), f(a.conj(), b), f(b.conj(), c)]),
     np.array([f(t, b), f(a, a), f(a.conj(), c)]),
     np.array([f(t, c), f(a, b)]),
     np.array([f(a, c), f(b, b)]),
     np.array([f(c, c)])]


def forms(r, z):
    h = [(r @ q0.reshape(4, -1)).reshape(7, 7)]
    for m in Q:
        H = (z[:len(m)] @ m.reshape(len(m), -1)).reshape(7, 7)
        z = z[len(m):]
        h.extend((H.real, H.imag))
    return normalize(np.array(h).reshape(11, 49)).reshape(11, 7, 7)


def trial(seed, kind, n):
    rng = np.random.default_rng(seed)
    maxima = []
    for i in range(n):
        if kind == 0:
            r = rng.choice([-1., 1.], 4)
            z = rng.choice([-1., 1.], 11)
        elif kind == 1:
            r = rng.standard_normal(4)
            z = rng.standard_normal(11)
        else:
            r = rng.standard_normal(4)
            z = rng.standard_normal(11) + 1j*rng.standard_normal(11)
        H = forms(r, z)
        # The final component in one input may be assumed to vanish.
        X = normalize(rng.normal(size=(30, 7))*np.array([1]*5 + [0]*2))
        Y = normalize(rng.normal(size=(30, 7)))
        m = step(H, X, Y, steps=30)[0].min()
        if m > 1.e-7:
            m = min(m, probe(H, rng, starts=400, steps=60)[0].min())
        maxima.append(m)
    print('kind', kind, 'max of minimum residuals', max(maxima), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=243617)
    parser.add_argument('--rounds', type=int, default=3000)
    args = parser.parse_args()
    print(args, flush=True)
    for k in range(3):
        trial(args.seed, k, args.rounds)

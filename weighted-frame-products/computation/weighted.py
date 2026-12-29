#!/usr/bin/env python3
"""Exploratory search for two Hermitian circulants in the weighted product."""
import numpy as np
from scipy.optimize import least_squares


def solve(q, L, tries=20):
    h = (q-1)//2
    D = np.exp(-2j*np.pi/q*np.outer(np.arange(q), np.arange(1, h+1)))

    def value(x, jac=False):
        z = np.exp(1j*x).reshape((2, h))
        f = 2*(z@D.T).real
        if not jac:
            return (L*f[0]**2+f[1]**2-(L+1)*(q-1))/(q*(L+1))
        return -4*np.c_[L*f[0, :, None]*(D*z[0]).imag,
                        f[1, :, None]*(D*z[1]).imag]/(q*(L+1))

    rng = np.random.default_rng(q*900+L)
    best = float('inf')
    for _ in range(tries):
        x = rng.uniform(-np.pi, np.pi, 2*h)
        res = least_squares(value, x, jac=lambda x: value(x, True), max_nfev=100,
                            ftol=1e-13, gtol=1e-13, xtol=1e-13, method='lm')
        if res.cost < best:
            best, xb = res.cost, res.x
        if res.cost < 1e-20:
            break
    sigma = np.linalg.svd(value(xb, True), compute_uv=False)[-1]
    print(q, L, f'{best:.9g}', f'{sigma:.9g}', sep=',')


if __name__ == '__main__':
    print('q,L,objective,sigma_min')
    for q in range(3, 52, 2):
        for L in range(1, 14, 2):
            solve(q, L)

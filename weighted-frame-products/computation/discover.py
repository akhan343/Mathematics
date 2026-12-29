#!/usr/bin/env python3
"""Candidate production only. The separate checker needs no scientific library."""
import argparse
from pathlib import Path
import subprocess

import numpy as np
from numpy.fft import fft, ifft
from scipy.optimize import minimize


def unpack(x, d):
    h = (d - 1) // 2
    a = np.zeros(d, dtype=complex)
    z = np.exp(1j * x)
    a[1:h+1] = z[:h]
    if h:
        a[-h:] = z[:h][::-1].conj()
    if d % 2 == 0:
        a[d//2] = 1
    b = np.r_[1., z[h:]]
    return a, b


def obj(x, d):
    """Squared Fourier energy error, with its FFT adjoint gradient."""
    a, b = unpack(x, d)
    A, B = fft(a).real, fft(b)
    r = (A*A + abs(B)**2 + 1)/d - 2
    ga = 4*(a.conj()*ifft(A*r)).imag
    gb = 2*(b.conj()*ifft(B*r)).imag
    return .5*(r @ r), np.concatenate([ga[1:(d+1)//2], gb[1:]])


def candidate(d, attempt):
    seed = d + attempt*100000
    x = np.random.default_rng(seed).uniform(-np.pi, np.pi, d-1+(d-1)//2)
    result = minimize(obj, x, args=(d,), method="L-BFGS-B", jac=True,
                      options={"ftol": 1e-16, "gtol": 1e-10, "maxiter": 800})
    z = np.exp(1j*result.x)
    negative = z.real < 0
    u = np.angle(z*(1-2*negative))/2
    p = np.rint(np.tan(u)*2**22).astype(np.int64)
    line = ' '.join(map(str, [d, *map(int, 2*p+negative)])) + '\n'
    return line, f"{d},{seed},{result.nit},{result.fun:.9g}"


def generate(first, last, verifier, stem, sparse=False):
    paths = [Path(str(stem)+suffix) for suffix in ('.txt', '.csv', '.search.csv')]
    with (paths[0].open('w') as anchors, paths[1].open('w') as bounds,
          paths[2].open('w') as search):
        print('d,seed,iterations,objective', file=search)
        from ranges import dimensions
        for i, d in enumerate(dimensions(first, last, sparse)):
            for attempt in range(40):
                line, metrics = candidate(d, attempt)
                proc = subprocess.run([verifier, str(d), str(d)], input=line,
                                      capture_output=True, text=True)
                if proc.returncode == 0:
                    header, exact = proc.stdout.splitlines()
                    if i == 0:
                        print(header, file=bounds)
                    print(exact, file=bounds, flush=True)
                    print(line, file=anchors, end='', flush=True)
                    print(metrics, file=search, flush=True)
                    if d % 25 == 0 or attempt or d == last:
                        print(metrics, flush=True)
                    break
                if proc.returncode != 1:
                    raise RuntimeError(proc.stderr)
            else:
                raise RuntimeError(f"no passing anchor found for {d}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("verifier")
    parser.add_argument("stem")
    parser.add_argument("--sparse", action="store_true")
    args = parser.parse_args()
    generate(args.first, args.last, args.verifier, args.stem, args.sparse)

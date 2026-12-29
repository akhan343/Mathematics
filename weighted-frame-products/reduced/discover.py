#!/usr/bin/env python3
"""Numerical candidates only. The separate integer checker certifies existence.

From FR09, with the scientific Python packages of computation/requirements.txt:
  python3 reduced/discover.py --output /tmp/new-candidates
  python3 reduced/discover.py 4097 --attempt 4 --force

Default k bound 2672 skips the three dimensions 4131, 6425 and 7803 where
the subgroup is trivial. These use the separate full-size search and verifier.
Output codes are 2*p+e for (-1)**e * (Q+i*p)/(Q-i*p), Q = 2**50.
Saved residuals are maximum absolute real or imaginary components at the
rounded phases. Min singular values concern angle coordinates before rounding.
"""
from pathlib import Path
import argparse
import os
import time

for name in ("OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS",
             "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np
from scipy.fft import fft, ifft
from scipy.optimize import minimize
from scipy.linalg import solve, eigvalsh

HERE = Path(__file__).resolve().parent
Q = 2**50


def prime_power_factors(d):
    """Pairs of a prime p and the exact power of p dividing d."""
    p = 2
    while p*p <= d:
        if d % p == 0:
            power = 1
            while d % p == 0:
                power *= p
                d //= p
            yield p, power
        p += 1
    if d > 1:
        yield d, d


def classes(d):
    """Same ordering as orbits/search.py. Omit principal units at repeated primes.

    If p**2 divides d, the unit 1+d/p fixes each multiple of p and cycles
    each remaining set of p lifts modulo d/p. Invariance would force a
    positive real autocorrelation sum at d/p. Retain the odd-order roots
    of unity modulo each exact prime power separately.
    """
    if d < 3 or d % 2 == 0:
        raise ValueError("expected odd dimension at least 3")
    factors = [(r, (p-1)//((p-1) & -(p-1))) for p,r in prime_power_factors(d)]
    H = [u for u in range(1,d) if all(pow(u,odd,r)==1 for r,odd in factors)]
    labels = [-1]*d
    labels[0] = 0
    reps = [0]
    for t in range(1, d):
        if labels[t] >= 0:
            continue
        for sign in (1, -1):
            for u in H:
                j = sign*u*t % d
                if labels[j] not in (-1, len(reps)):
                    raise ValueError("unpaired orbit")
                labels[j] = len(reps)
            reps.append(sign*t % d)
    return np.asarray(reps), np.asarray(labels)


def collect(labels, data):
    return np.bincount(labels, data.real) + 1j*np.bincount(labels, data.imag)


class Problem:
    def __init__(self, d):
        self.d = d
        reps, labels = classes(d)
        self.labels = labels
        self.reps = reps
        self.k = k = len(reps)-1
        self.h = k//2
        self.sizes = np.bincount(labels)
        self.scale = np.sqrt(np.r_[self.sizes[1::2], self.sizes[1:]])
        if k <= 420:
            # Fourier transform restricted to functions constant on each orbit.
            roots = np.exp((-2j*np.pi/d)*np.arange(d))
            j = np.arange(d)
            self.F = np.array([collect(labels, roots[t*j % d]) for t in reps])
            self.back = self.F.conj() / d
        else:
            self.F = None

    def phases(self, z):
        a = np.empty(self.k+1, complex)
        a[0], a[1::2], a[2::2] = 0, z[:self.h], z[:self.h].conj()
        b = np.r_[1, z[self.h:]]
        return a,b

    def energy(self, u):
        """The gradient is constant per orbit before summation. The variables u
        are angles scaled by sqrt(orbit size) for diagonal preconditioning.
        """
        a, b = self.phases(np.exp(1j*u/self.scale))
        if self.F is None:
            A, B = fft(a[self.labels]).real, fft(b[self.labels])
            resid = (A*A+abs(B)**2+1)/self.d-2
            fun = .5*(resid @ resid)
            ra, rb = ifft(A*resid)[self.reps], ifft(B*resid)[self.reps]
        else:
            A, B = (self.F @ a).real, self.F @ b
            resid = (A*A+abs(B)**2+1)/self.d-2
            fun = .5*((resid*self.sizes) @ resid)
            ra, rb = self.back @ (A*resid), self.back @ (B*resid)
        ga = 4*(a.conj()*ra).imag[1::2]
        gb = 2*(b.conj()*rb).imag[1:]
        return fun, np.concatenate((ga, gb))*self.scale

    def system(self, z, jac=True):
        """Unweighted correlations, real rows first, then imaginary rows.
        Opposite a labels have opposite angles, yielding a factor 2.
        """
        a, b = (v[self.labels] for v in self.phases(z))
        F = np.empty(self.h, complex)
        J = np.empty((self.h, 3*self.h), complex) if jac else None
        for i,t in enumerate(self.reps[1::2]):
            ca = a*np.roll(a, -t).conj()
            cb = b*np.roll(b, -t).conj()
            F[i] = ca.sum()+cb.sum()
            if jac:
                J[i,:self.h] = 2j*collect(self.labels, ca-np.roll(ca, t))[1::2]
                J[i,self.h:] = 1j*collect(self.labels, cb-np.roll(cb, t))[1:]
        return np.concatenate((F.real,F.imag)), (np.vstack((J.real, J.imag)) if jac else None)

    def search(self, seed, maxiter):
        init = np.random.default_rng(seed).uniform(-np.pi,np.pi,len(self.scale))*self.scale
        res = minimize(self.energy, init, method="L-BFGS-B", jac=True,
            options=dict(ftol=1.e-17, gtol=1.e-10, maxiter=maxiter, maxcor=12))
        x = res.x/self.scale
        if res.fun > 1.e-5:
            return None,(res.nit, res.fun, 0, np.inf, 0.)
        for it in range(5):
            F,J = self.system(np.exp(1j*x))
            G = J@J.T
            if np.abs(F).max() <= 5.e-12 or it == 4:
                break
            x -= J.T@solve(G, F, assume_a='pos', check_finite=False)
        z = np.exp(1j*x)
        sign = np.where(z.real < 0, -1, 1)
        p = np.rint(Q*(z.imag/(sign+z.real))).astype(np.int64)
        if np.abs(p).max() > Q:
            raise ArithmeticError("anchor outside chart")
        codes = 2*p+(sign < 0)
        z = sign*((Q+1j*p)/(Q-1j*p))
        check,_ = self.system(z, jac=False)
        resid = np.abs(check).max()
        least = np.sqrt(max(0., eigvalsh(G, subset_by_index=(0,0), check_finite=False)[0]))
        return codes,(res.nit, res.fun, it, resid, least)


def validate(dims):
    """Finite-difference tests, never used for verification."""
    print("d,k,compressed,objective_fft_diff,gradient_fft_diff,jacobian_direction_diff")
    for d in dims:
        prob = Problem(d)
        rng = np.random.default_rng(1000+d)
        u = rng.normal(size=len(prob.scale))
        y = rng.normal(size=len(prob.scale))
        y *= .01/np.linalg.norm(y)
        f1,g1 = prob.energy(u*prob.scale)
        compressed = prob.F is not None
        if compressed:
            prob.F = None
            f2,g2 = prob.energy(u*prob.scale)
            f_err = abs(f1-f2)/max(1.,abs(f2))
            g_err = np.max(np.abs(g1-g2))/max(1.,np.max(np.abs(g2)))
            if max(f_err,g_err) >= 1.e-9:
                raise ArithmeticError("FFT disagrees",d)
        t = 1.e-4
        _,J = prob.system(np.exp(1j*u))
        left = prob.system(np.exp(1j*(u-t*y)),False)[0]
        right = prob.system(np.exp(1j*(u+t*y)),False)[0]
        diff = np.abs(J@y-(right-left)/(2*t)).max()
        if diff >= 1.e-5:
            raise ArithmeticError("angle Jacobian disagrees",d)
        errors = f"{f_err:.5g},{g_err:.5g}" if compressed else ","
        print(f"{d},{prob.k},{int(compressed)},{errors},{diff:.5g}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dims", nargs="*", type=int, help="default targets.txt")
    ap.add_argument("--attempt", type=int, default=0, help="initial attempt index, seed = d+100000*attempt")
    ap.add_argument("--tries", type=int, default=20)
    ap.add_argument("--maxiter", type=int, default=1200)
    ap.add_argument("--min-singular", type=float, default=.5)
    ap.add_argument("--output", type=Path, default=HERE/"candidates")
    ap.add_argument("--force", action="store_true", help="replace existing files on success")
    ap.add_argument("--min-k", type=int, default=1)
    ap.add_argument("--max-k", type=int, default=2672, help="default 2672 omits the full-size cases")
    ap.add_argument("--validate", action="store_true", help="test derivative and Fourier calculations only")
    args = ap.parse_args()
    if args.validate:
        validate(args.dims or [4097,4103,4113,4265,5397,5733,7857,8187])
        return
    args.output.mkdir(parents=True, exist_ok=True)
    dims = args.dims or [int(t) for t in (HERE/"targets.txt").read_text().split()]
    print("d,k,seed,iters,objective,newton,residual,min_singular,elapsed_sec,status", flush=True)
    failed = []
    for d in dims:
        path = args.output/f"{d}.txt"
        if path.exists() and not args.force:
            continue
        prob = Problem(d)
        if not args.min_k <= prob.k <= args.max_k:
            continue
        for attempt in range(args.attempt,args.attempt+args.tries):
            seed = d+100000*attempt
            t = time.monotonic()
            try:
                codes, diag = prob.search(seed,args.maxiter)
            except np.linalg.LinAlgError:
                codes,diag=None,(0,np.inf,0,np.inf,0.)
            it,obj,n,err,least = diag
            ok = codes is not None and err < 1.e-10 and least > args.min_singular
            if ok:
                line = " ".join(map(str,[d,prob.k,*map(int,codes)]))+"\n"
                path.write_text(line)
            print(f"{d},{prob.k},{seed},{it},{obj:.4e},{n},{err:.4e},{least:.6g},"
                  f"{time.monotonic()-t:.3f},{'saved' if ok else 'retry'}",flush=True)
            if ok:
                break
        else:
            failed.append(d)
    if failed:
        raise SystemExit("failed: "+" ".join(map(str,failed)))


if __name__ == "__main__":
    main()

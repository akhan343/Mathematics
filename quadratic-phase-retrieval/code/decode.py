"""Spectral least-squares decoders and reproducible diagnostics.

Inputs to decode() are the unscaled real measurements, in certificate order.
Model "four" uses complex signals. "seven" uses a principal restriction of the
real eight-dimensional design. All floating-point results are diagnostics.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import numpy as np


ROOT = Path(__file__).resolve().parents[1] / "certificates"


def load(name):
    obj = json.loads((ROOT / f"{name}.json").read_text())
    if name == "four":
        ar, ai = np.asarray(obj["A"], dtype=float).transpose(3,0,1,2)
        return ar+1j*ai, 1/np.asarray(obj["norm_squared"],dtype=float), 0.5
    if name not in ("seven","eight"):
        raise ValueError("unknown model")
    return np.asarray(obj["A"][:12],float), np.asarray(obj["w"][:12],float), 72.


def measure(model, x):
    A, _, _ = model
    return np.einsum("i,aij,j->a",x.conj(),A,x).real


def decode(model, z):
    A, w, rho = model
    z = np.asarray(z, dtype=float)
    if z.shape != w.shape or not np.isfinite(z).all():
        raise ValueError("expected a finite real measurement vector in certificate order")
    s = np.max(np.abs(z))
    if s == 0:
        return np.zeros(A.shape[-1],dtype=A.dtype)
    M = np.einsum("i,ijk->jk",w*(z/s),A)
    vals, vecs = np.linalg.eigh(M)
    return (np.sqrt(s)*np.sqrt(max(0.,vals[-1])/rho))*vecs[:,-1]


def unmix_definite(z):
    # Restore the first twelve rows from the all-positive definite variant.
    z = np.asarray(z,dtype=float)
    s = np.max(np.abs(z))
    if s == 0:
        return np.zeros(12)
    y = z/s
    a = y[2]
    if a <= 0:
        raise ValueError("nonzero exact data require a positive pole measurement")
    q = y-13*a
    q[2] = 0
    _, w, _ = load("eight")
    q[2] = (np.dot(w,q*q)/(8*a)-a)/2
    return s*q


def check(name, rng, count):
    model = load(name)
    A,w,rho = model
    d = A.shape[1]
    definite = np.asarray(json.loads((ROOT/"definite.json").read_text())["A"],float)
    if np.any(decode(model,np.zeros(len(w))) != 0):
        raise ArithmeticError("nonzero reconstruction at zero")
    def sample():
        v = rng.normal(size=d)
        if np.iscomplexobj(A):
            v = v+1j*rng.normal(size=d)
        return v/np.linalg.norm(v)
    err,err_pd,worst,identity,mingap = 0.,0.,0.,0.,np.inf
    for i in range(count):
        scale = (1.,1.e-140,1.e140)[i%3]
        x = sample()
        z = measure(model,x)
        estimate = decode(model, (scale*scale)*z)/scale
        def distance(y):
            phase = np.vdot(x,y)
            return np.linalg.norm(y-x*(phase/abs(phase) if phase else 1))
        err = max(err,distance(estimate))
        if name == "eight":
            q = measure((definite,None,None),x)
            u = decode(model,unmix_definite((scale*scale)*q))/scale
            err_pd = max(err_pd,distance(u))
        M = np.einsum("a,aij->ij",z*w,A)
        values = np.linalg.eigvalsh(M)
        mingap = min(mingap,values[-1]-values[-2])
        identity = max(identity,abs(w@(z*z)-rho))
        noise = rng.normal(size=w.shape) / np.sqrt(w)
        noise *= 10.**rng.uniform(-6.,0.)/np.sqrt(w@(noise**2))
        y = decode(model,z+noise)
        if name == "four":
            H = np.outer(x,x.conj())-np.outer(y,y.conj())
            val = np.linalg.norm(H)**2 / 8
            t = sample()
            D = measure(model,x)-measure(model,t)
            H = np.outer(x,x.conj())-np.outer(t,t.conj())
            omega = x[0]*t[1]-x[1]*t[0]+x[2]*t[3]-x[3]*t[2]
            identity = max(identity,abs(w@(D*D)-np.linalg.norm(H)**2/2-abs(omega)**2))
        else:
            val = 3*np.linalg.norm(x-y)**2*np.linalg.norm(x+y)**2
        worst = max(worst,val/(w@(noise**2)))
    print(f"{name:5}   maximum relative error up to phase {err:.4g}")
    if name == "eight":
        print(f"        after positive-definite unmixing {err_pd:.4g}")
    print(f"        worst identity residual {identity:.4g}, smallest unit spectral gap {mingap:.6g}")
    print(f"        largest noisy error / squared bound {worst:.6g}")
    if max(err,err_pd,identity) > 1e-10 or worst > 1.000001 or mingap < rho/3-1e-9:
        raise ArithmeticError(name)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=1148)
    p.add_argument("--count",type=int,default=1500)
    options = p.parse_args()
    if options.count < 1:
        p.error("--count must be positive")
    rng = np.random.default_rng(options.seed)
    print("NumPy",np.__version__,"seed",options.seed,"samples per model",options.count)
    print("Zero plus signal scales 1, 1e-140 and 1e140. Noise tests at unit signal scale.")
    for model in ("four","seven","eight"):
        check(model,rng,options.count)


if __name__ == "__main__":
    main()


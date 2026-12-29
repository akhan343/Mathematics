"""Numerical probe only. Search weighted commutative pairs on multiplicative orbits."""
import numpy as np
from scipy.optimize import least_squares
from product import pp


def reduced(p, N, count=10, rng=None):
    # Choose the largest odd-order subgroup. Negation pairs its cosets.
    assert pp(p)==(p,1)
    e=(p-1) & -(p-1)
    h=e//2
    subgroup = {pow(j, e, p) for j in range(1,p)}
    assert len(subgroup) == (p-1)//e
    seen=set()
    reps=[]
    for j in range(1,p):
        if j in seen:
            continue
        reps.append(j)
        seen.update(t*j*s%p for s in subgroup for t in [-1,1])
    assert len(reps)==h
    chars=np.exp(2j*np.pi/p*np.outer([0]+reps+[-j for j in reps],np.arange(p)))
    F=np.stack([chars[:,[(j*k)%p for k in subgroup]].sum(axis=1) for j in reps],axis=1)

    def pair(x):
        a=np.exp(1j*x.reshape(2,h))
        return F*a[:,None,:]

    def fun(x):
        a,b=2*pair(x).real.sum(axis=2)
        return ((N-1)*a**2+b**2-N*(p-1))[:-1]/(N*p)

    def jac(x):
        z=pair(x)
        w=-8*z.real.sum(axis=2)[:,:,None]*z.imag
        return np.hstack([(N-1)*w[0],w[1]])[:-1]/(N*p)

    if rng is None:
        rng=np.random.default_rng(20261229)
    best=None
    for _ in range(count):
        res=least_squares(fun,rng.uniform(-np.pi,np.pi,e),jac=jac,
                          max_nfev=120,gtol=1e-13,xtol=1e-13,ftol=1e-13)
        if best is None or res.cost < best.cost:
            best=res
        if res.cost < 1e-22:
            break
    return np.linalg.norm(best.fun,np.inf), best.x


if __name__=='__main__':
    for p in [5,13,29,37,53,61,101,109,149,157,173,197,229,269,317,397,541,701,997,1009,17,41,73,97]:
        for N in [2,6,14]:
            if p>N:
                r,x=reduced(p,N,30)
                print(p,N,len(x),f'{r:.4g}',*np.round(x[:4],4),flush=True)

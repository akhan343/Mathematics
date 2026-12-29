"""Numerical Fourier search. The acceptance decision is in check.py."""
from pathlib import Path
from argparse import ArgumentParser
import numpy as np
from scipy.optimize import least_squares


def find(d, out):
    h=d//2
    indices=np.arange(1,h+1)
    R=2*np.exp(2j*np.pi/d*np.outer(indices,indices))
    def f(x,jac=False):
        u,v=np.cos(x),np.sin(x)
        a,b=R.real@u,R.imag@v
        if jac:
            return (2/d)*(-a[:,None]*R.real*v + b[:,None]*R.imag*u)
        return (a*a+b*b-d+1)/d
    rng=np.random.default_rng(d)
    for k in range(30):
        y=least_squares(f,rng.uniform(-np.pi,np.pi,h),jac=lambda x:f(x,True),
                        gtol=1e-12,max_nfev=100,method='lm')
        if y.cost<1e-17:
            break
    else:
        raise RuntimeError(d)
    # Return to the autocorrelations to avoid accumulating phase errors
    # from the numerical Fourier matrix.
    x=y.x.copy()
    l,s=indices[None,:],indices[:,None]
    for i in range(3):
        u,v=np.cos(x),np.sin(x)
        r=np.r_[0,u+v,(u-v)[::-1]]
        J=2*(r[-l]*(r[(l+s)%d]+r[(l-s)%d])-r[l]*(r[(s-l)%d]+r[(-l-s)%d]))
        F=r[(s+np.arange(d)[None,:])%d]@r
        if i<2:
            x-=2*np.linalg.solve(J,F)
    sign=np.where(u>=0,1,-1)
    codes=2*np.rint(2**50*v/(u+sign)).astype(np.int64)+(sign<0)
    M=np.rint(2**42*np.linalg.inv(J))
    with (out/f'{d}.txt').open('w') as stream:
        print(d,*codes,file=stream)
        for row in M:
            print(*map(int,row),file=stream)
    print(d,k+1,y.cost,np.max(abs(F)),np.linalg.svd(J,compute_uv=False)[-1],
          np.linalg.cond(J),np.linalg.norm(M,np.inf)/2**42,sep=',',flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).parent/'records')
    args=parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    print('d,attempts,frequency_cost,max_residual,sigma_min,condition,inverse_inf')
    for d in range(3,202,2):
        find(d,args.output)


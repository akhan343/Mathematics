"""Find multiplier-invariant right-inverse certificates. No proof decisions."""
from collections import Counter
from pathlib import Path
from math import gcd, lcm
import json, sys
import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import qr
import mpmath as mp

def classes(d):
    units = [u for u in range(1,d) if gcd(u,d)==1]
    twopart = len(units) & -len(units)
    subgroup = sorted({pow(u,twopart,d) for u in units})
    labels = [-1]*d
    reps, unit, idx = [], [0]*d, [0]*d
    labels[0] = 0
    for t in range(1,d):
        if labels[t] >= 0:
            continue
        for sign in [1,-1]:
            for u in subgroup:
                j = sign*u*t % d
                if labels[j] >= 0 and labels[j] != len(reps)+1+int(sign<0):
                    raise ValueError('not an odd orbit')
                labels[j] = len(reps)+1+int(sign<0)
                unit[j] = u
                idx[j] = len(reps)
        reps.extend([t,t])
    return reps,labels,unit,idx

def solve(d):
    reps,labels,unit,idx = classes(d)
    edges = [Counter((labels[i],labels[(i+t)%d]) for i in range(d)) for t in reps[::2]]
    ans = solve_system(d,edges)
    ans.update(s=reps,labels=labels,reIdx=idx,imIdx=[i+1 for i in idx],unit=unit)
    return ans

def solve_system(d,edges):
    k = 2*len(edges)
    print('d',d,'k',k, flush=True)
    if k > 64:
        raise ValueError('too many variables')
    h,m = k//2,3*k//2
    basis = np.eye(m,dtype=int)
    a = np.zeros((k+1,m),int)
    b = a.copy()
    a[1::2,:] = basis[:h]
    a[2::2,:] = -basis[:h]
    b[1:,:] = basis[h:]
    T = np.array([[edge[i,j] for i in range(k+1) for j in range(k+1)]
                  for edge in edges],float)
    A = (a[:,None,:]-a[None,:,:]).reshape(-1,m)
    B = (b[:,None,:]-b[None,:,:]).reshape(-1,m)
    Ta = T.copy()
    Ta[:,::k+1] = 0
    Ta[:,:k+1] = 0
    def jac(x):
        y = 1j*((Ta*np.exp(1j*(A@x)))@A+(T*np.exp(1j*(B@x)))@B)
        return np.stack((y.real,y.imag),axis=1).reshape(k,m)
    def fun(x):
        y = Ta@np.exp(1j*(A@x)) + T@np.exp(1j*(B@x))
        return np.stack((y.real,y.imag),axis=1).reshape(k)
    rng = np.random.default_rng(d)
    for trial in range(200):
        x=least_squares(fun, rng.uniform(-np.pi,np.pi,m),jac=jac,
                        gtol=1e-12,ftol=1e-13,xtol=1e-13,max_nfev=200).x
        if np.linalg.norm(fun(x))<1e-6 and np.linalg.svd(jac(x),compute_uv=False)[-1]>0.05:
            break
    else:
        raise RuntimeError(d)
    J=jac(x)
    active=list(map(int,qr(J,pivoting=True)[2][:k]))
    print('attempt', trial+1,'residual',np.linalg.norm(fun(x)), 'min_singular',
          np.linalg.svd(J,compute_uv=False)[-1], 'square_system_cond',
          np.linalg.cond(J[:,active]),flush=True)
    mp.mp.dps=75
    x=list(map(mp.mpf,x))
    def refine(x):
        z=[mp.exp(1j*x[i]) for i in range(m)]
        za=[0]+[w for y in z[:h] for w in (y,mp.conj(y))]
        zb=[1]+z[h:]
        M=mp.matrix(k,k)
        F=mp.matrix(k,1)
        for p,edge in enumerate(edges):
            v = 0
            g = [0]*m
            for (i,j),count in edge.items():
                for val,pattern in ((za,a),(zb,b)):
                    t=count*val[i]*mp.conj(val[j])
                    v += t
                    for l in np.nonzero(pattern[i]-pattern[j])[0]:
                        g[l] += 1j*int(pattern[i,l]-pattern[j,l])*t
            F[2*p],F[2*p+1]=mp.re(v),mp.im(v)
            for w,l in enumerate(active):
                M[2*p,w], M[2*p+1,w] = mp.re(g[l]),mp.im(g[l])
        return F,M
    for it in range(7):
        f,J=refine(x)
        if mp.norm(f) < mp.mpf('1e-50'):
            break
        step=mp.lu_solve(J,f)
        for l,v in zip(active,step):
            x[l] -= v
    f,J=refine(x)
    print('mp residual', mp.nstr(mp.norm(f),6), flush=True)
    E = 10**12
    inverse = (J**-1)/2
    W=np.zeros((m,k),dtype=object)
    for i,l in enumerate(active):
        for j in range(k):
            W[l,j]=int(mp.nint(E*inverse[i,j]))
    Q=10**27
    def anchor(t):
        sign = 1 if mp.cos(t) >= 0 else -1
        p=int(mp.nint(Q*mp.sin(t)/(mp.cos(t)+sign)))
        den=Q*Q+p*p
        x,y=sign*(Q*Q-p*p),sign*2*Q*p
        g=gcd(gcd(x,y),den)
        return x//g,y//g,den//g
    ans=list(map(anchor,x))
    D=lcm(*(z for _,_,z in ans))
    vals=[(x*(D//z),y*(D//z)) for x,y,z in ans]
    ar,ai=zip(*([(0,0)]+[v for x,y in vals[:h] for v in [(x,y),(x,-y)]]))
    br,bi=zip(*([(D,0)]+vals[h:]))
    return dict(d=d,k=k,D=D,E=E,ar=ar,ai=ai,br=br,bi=bi,A=(a@W).tolist(),
                B=(b@W).tolist(),im=[False,True]*h)

if __name__=='__main__':
    for arg in sys.argv[1:]:
        out=solve(int(arg))
        (Path(__file__).parent/(arg+'.json')).write_text(json.dumps(out,indent=1)+'\n')

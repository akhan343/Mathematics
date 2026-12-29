"""Numerical search in the nine relation classes of two odd Paley schemes."""
from pathlib import Path
import argparse
from math import gcd, lcm
from itertools import product
import json
import csv
import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import qr
import mpmath as mp

root = Path(__file__).resolve().parent


def prime_power(n):
    if n < 2:
        return False
    for p in range(2,n+1):
        if n%p == 0:
            while n%p == 0:
                n //= p
            return n == 1


def targets():
    with (root.parent/'catalogue'/'coverage.csv').open() as f:
        for row in csv.DictReader(f):
            d = int(row['d'])
            if row['lean'] or d%2 == 0:
                continue
            for p in range(3,int(d**.5)+1,2):
                q, r = divmod(d,p)
                if r == 0 and prime_power(p) and prime_power(q):
                    yield (q,p) if p%4==1 and q%4==3 else (p,q)
                    break


def table(p):
    z = np.sqrt(p)*(1j if p%4 == 3 else 1)
    return np.array([[1,(p-1)/2,(p-1)/2],[1,(-1+z)/2,(-1-z)/2],
                     [1,(-1-z)/2,(-1+z)/2]])


def reverse(p,i):
    return -i%3 if p%4 == 3 else i


def count(p,t,i,j):
    if not t:
        return (1 if not i else p//2) if i==j else 0
    if not i:
        return int(j==reverse(p,t))
    if not j:
        return int(i==t)
    return p//4 + (1 if p%4==3 else -1)*int(i==reverse(p,t) and j==t)


def search(p,q,trials):
    d=p*q
    L=np.kron(table(p),table(q))
    opp=[3*reverse(p,i//3)+reverse(q,i%3) for i in range(9)]
    fixed=[i for i in range(1,9) if i == opp[i]]
    free=[i for i in range(1,9) if i < opp[i]]
    rng=np.random.default_rng(d)
    m=8+len(free)
    A=np.zeros((9,m),int)
    for j,i in enumerate(free):
        A[i,j]=1
        A[opp[i],j]=-1
    B=np.zeros_like(A)
    B[1:,len(free):]=np.eye(8,dtype=int)
    def mask(signs):
        a=np.ones(9,int)
        a[0]=0
        a[fixed]=signs
        return a
    choices=list(product([1,-1],repeat=len(fixed)))
    if fixed:
        choices=choices[:len(choices)//2]
    if not free:
        choices=[s for s in choices if np.max(np.abs(L@mask(s)))**2 < 2*d-1]
    if not choices:
        return None
    for trial in range(trials):
        a=mask(choices[trial%len(choices)])
        def fun(x,jac=False):
            u=a*np.exp(1j*(A@x))
            v=np.exp(1j*(B@x))
            c,z=L@u,L@v
            if jac:
                return (-2*((L@(u[:,None]*A))*c.conj()[:,None]+
                            (L@(v[:,None]*B))*z.conj()[:,None]).imag)[:-1]
            return (abs(c)**2+abs(z)**2-2*d+1)[:-1]
        sol=least_squares(fun,rng.uniform(-np.pi,np.pi,m),jac=lambda x:fun(x,True),
                          max_nfev=150,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        err=np.linalg.norm(sol.fun)
        s=np.linalg.svd(sol.jac,compute_uv=False)[-1]
        if err<1e-5 and s>1e-4:
            break
    else:
        return None
    points=[(t,i) for t in range(1,9) if t<=opp[t]
            for i in range(1+int(t<opp[t]))]
    assert len(points)==8
    weights={t:[(i,j,c) for i in range(9) for j in range(9)
                if (c:=count(p,t//3,i//3,j//3)*count(q,t%3,i%3,j%3))]
             for t,_ in points}
    mp.mp.dps=68
    active=list(map(int,qr(sol.jac,pivoting=True)[2][:8]))
    x=list(map(mp.mpf,sol.x))
    def refine(x):
        z=[mp.exp(1j*t) for t in x]
        u=list(map(int,a))
        for j,i in enumerate(free):
            u[i]=z[j]
            u[opp[i]]=mp.conj(z[j])
        v=[1]+z[len(free):]
        F,J=mp.matrix(8,1),mp.matrix(8,8)
        values={}
        for t,edges in weights.items():
            value,g=0,[0]*m
            for i,j,w in edges:
                for phases,dirs in [(u,A),(v,B)]:
                    h=w*phases[i]*mp.conj(phases[j])
                    value+=h
                    for l in np.nonzero(dirs[i]-dirs[j])[0]:
                        g[l]+=int(dirs[i,l]-dirs[j,l])*1j*h
            values[t]=value,g
        for r,(t,im) in enumerate(points):
            value,g=values[t]
            part=mp.im if im else mp.re
            F[r]=part(value)
            for j,l in enumerate(active):
                J[r,j]=part(g[l])
        return F,J
    for _ in range(6):
        f,J=refine(x)
        if mp.norm(f)<mp.mpf('1e-45'):
            break
        step=mp.lu_solve(J,f)
        for l,v in zip(active,step):
            x[l]-=v
    f,J=refine(x)
    if mp.norm(f)>mp.mpf('1e-35'):
        raise ArithmeticError('refine')
    E=10**12
    W=np.zeros((m,8),dtype=object)
    inv=J**-1
    for i,l in enumerate(active):
        for j in range(8):
            W[l,j]=int(mp.nint(E*inv[i,j]/2))
    def anchor(t):
        sign=1 if mp.cos(t)>=0 else -1
        Q=10**27
        k=int(mp.nint(Q*mp.sin(t)/(mp.cos(t)+sign)))
        den=Q**2+k**2
        x,y=sign*(Q**2-k**2),sign*2*Q*k
        g=gcd(x,y,den)
        return x//g,y//g,den//g
    raw=list(map(anchor,x))
    D=lcm(*(z for _,_,z in raw))
    vals=[(x*(D//z),y*(D//z)) for x,y,z in raw]
    aa=[(int(v)*D,0) for v in a]
    for j,i in enumerate(free):
        aa[i]=vals[j]
        aa[opp[i]]=aa[i][0],-aa[i][1]
    ar,ai=zip(*aa)
    br,bi=zip(*([(D,0)]+vals[len(free):]))
    print(d,p,q,trial+1,err,s,np.linalg.cond(sol.jac[:,active]),mp.nstr(mp.norm(f),6),flush=True)
    return dict(m=p,n=q,D=D,E=E,ar=ar,ai=ai,br=br,bi=bi,A=(A@W).tolist(),B=(B@W).tolist())


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dims',nargs='*',type=int)
    parser.add_argument('--trials',type=int,default=18)
    parser.add_argument('--output',type=Path,default=root/'records')
    args=parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    print('d p q attempts residual sigma_min square_condition refined')
    for p,q in targets():
        if args.dims and p*q not in args.dims:
            continue
        path=args.output/f'{p*q}.json'
        if path.exists():
            continue
        result=search(p,q,args.trials)
        if result:
            path.write_text(json.dumps(result,separators=(',',':'))+'\n')
        else:
            print(p*q,p,q,'no_candidate',flush=True)


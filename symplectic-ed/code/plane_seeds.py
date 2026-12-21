"""Generate modular two-plane witnesses for all subsets of size two and three."""
import itertools
import json
import random
import resource
import sys
import time
from pathlib import Path

import flint
from flint.utils.flint_exceptions import DomainError
import numpy as np

P = 103
K = flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(P)([1, 0, 1]))
ZERO, ONE = K(0), K(1)
SEED = 20261220
TARGET = Path(__file__).resolve().parents[1]/"certificates"/"planes.json"


def matrix(rows):
    return np.array([[x if isinstance(x, flint.fq_default) else K(int(x)) for x in r] for r in rows], dtype=object)


def eye(n):
    return matrix(np.eye(n, dtype=int))


def inv(a):
    n = len(a)
    b = np.hstack((a, eye(n)))
    for j in range(n):
        i = next((i for i in range(j, n) if b[i, j] != 0), None)
        if i is None:
            raise ZeroDivisionError
        b[[j, i]] = b[[i, j]]
        b[j] = b[j] / b[j, j]
        for i in range(n):
            if i != j and b[i, j] != 0:
                b[i] -= b[j]*b[i, j]
    return b[:, n:]


def form(m):
    return matrix(np.kron([[0,1],[-1,0]],np.eye(m)))


def make(u, v, s, t, a, b):
    return [u, v, ZERO, s, ONE, ONE, ZERO, t, *a.ravel(), *b.ravel()]


def unpack(y):
    u,v,h,s,i,j,g,t = y[:8]
    a,b = np.array(y[8:],dtype=object).reshape(2,-1,2)
    return matrix([[u,h],[h,v]]),matrix([[i,g],[g,j]]),s,t,a,b


def eq(y, e, d):
    k,l,s,t,a,b = unpack(y)
    j = form(len(d)//2)
    u = np.diag(d)
    r = a@k+(j@a@form(1))*s+e@(e.T@a-eye(2))-u@b
    w = b@l+(j@b@form(1))*t-u.T@a

    def balances(a, l):
        c = a.T@a-l
        return [c[0,0],c[1,1],c[0,1],(a.T@j@a)[0,1]]
    return np.array([*balances(b,k), *balances(a,l), *r.ravel(), *w.ravel()], dtype=object)


def signs(n):
    for s in itertools.product([1,-1],repeat=n-1):
        yield np.array([K(1), *[K(x) for x in s]],dtype=object)


def oriented(d):
    m = len(d)//2
    for i in range(1 << (m-1)):
        chosen = [j+(m if (2*i)>>j & 1 else 0) for j in range(m)]
        other = [(j+m)%(2*m) for j in chosen]
        for eps in signs(m):
            a,b = eps*d[chosen],eps*d[other]
            if m == 3:
                alpha,beta,gamma = inv(matrix(zip(b,a,[-1]*3)))@(a*b)
                t = (1-gamma/(alpha*beta)).sqrt()
                ratio = (alpha-a)/(beta*t)
                X = inv(matrix([[1]*m,ratio,ratio**2]))@matrix([[1,0,1]])[0]
                x = np.array([v.sqrt() for v in X],dtype=object)
                y = ratio*x
            else:
                c,e = a[1]-a[0], b[0]-b[1]
                w = -(a[0]*c+b[1]*e)/(c*c+e*e)
                alpha,beta = a[0]+c*w,b[1]+e*w
                x = np.array([(1-w).sqrt(),w.sqrt()],dtype=object)
                y = np.array([-x[1],x[0]],dtype=object)
                t = (alpha-a[0])*x[0]/(beta*y[0])
            if alpha == 0 or beta == 0 or alpha**2==beta**2 or t*t==1:
                raise ZeroDivisionError
            for sig in signs(m):
                def place(x,y):
                    f = matrix([[0,0]]*(2*m))
                    f[chosen,0] = sig*x
                    f[:,1] = (-form(m)@matrix([[sig[chosen.index(j)]*y[chosen.index(j)]
                        if j in chosen else 0 for j in range(2*m)]]).T).ravel()
                    return f
                yield make(alpha**2,beta**2,alpha*beta*t,t,place(x,y),place(eps*x*alpha,eps*y*beta))


def repeated(d):
    a,b = d[:3],d[3:]
    u,h,l = inv(matrix([a*a+b*b, 2*a*b, [-1]*3]).T)@(a*a*b*b)
    q = u*u+h*h-l
    dis = (q*q-4*u*u*h*h).sqrt()
    for delta in [dis,-dis]:
        t = ((q+delta)/(2*u*u)).sqrt()
        s = h/t
        if u == 0 or t*t==1 or s*s==u*u:
            raise ZeroDivisionError
        y = (u*(1-t*t)-a*a)/(s*(1-t*t)+a*b*t)
        z,w = (u-s*y)/a,(u*y-s)/b
        c = inv(matrix([1+y*y,y,z*w]))@matrix([[2,0,0]])[0]
        h0,h1,h2 = c*(1-y*y)
        r0 = c[0].sqrt()
        r1 = (c[1]*(1+(h2*h2-h0*h0-h1*h1)/(2*h0*h1))/2).sqrt()
        r2 = (c[2]*(1+(h1*h1-h0*h0-h2*h2)/(2*h0*h2))/2).sqrt()
        for sig in signs(3):
            r = np.array([r0,r1,r2],dtype=object)*sig
            v = (c[1]-r[1]**2).sqrt()
            for b1 in [v,-v]:
                b2 = -(1-y[1]**2)*r[1]*b1/((1-y[2]**2)*r[2])
                b0 = np.array([ZERO,b1,b2],dtype=object)
                def place(X,Y):
                    return matrix([np.concatenate((r*X,b0*Y)),np.concatenate((-b0*X,r*Y))]).T
                yield make(u,u,s,t,place(ONE,y),place(z,w))


def coordinate(d):
    for i in [0,2]:
        for j in [1,3]:
            a = eye(4)[:,[i,j]]
            yield make(d[i]**2,d[j]**2,ZERO,ZERO,a,np.diag(d)@a)


def encode(a):
    return [[int(z) for z in v.to_list()] for v in a]


def table(d):
    m = len(d)//2
    seeds = list(oriented(d))+list(repeated(d) if m == 3 else coordinate(d))
    out = []
    ids = set()
    for seed in seeds:
        k,l,s,t,a,b = unpack(seed)
        y = np.array(seed,dtype=object)
        assert all(v == 0 for v in eq(y,a,d))
        z = a@b.T
        label = str(encode(z.ravel()))
        if label in ids or not all(any(v != 0 for v in z[i]) or any(v != 0 for v in z[i+m]) for i in range(m)):
            raise ZeroDivisionError
        ids.add(label)
        rows = [(eq(y+v,a,d)-eq(y-v,a,d))/2 for v in eye(len(y))]
        inverse = inv(np.array(rows,dtype=object))
        out.append(dict(point=encode(y),inverse=encode(inverse.ravel())))
    return out


def search(m):
    rng = random.Random(SEED+m)
    for trial in range(1,501):
        vals = rng.sample(range(1,P//2),2*m)
        d = matrix([vals])[0]
        try:
            rows = table(d)
        except (ZeroDivisionError,DomainError):
            continue
        print("pairs",m,"trial",trial,"datum",vals,"points",len(rows),flush=True)
        return dict(d=vals,points=rows)
    raise RuntimeError("No split fibre in the allotted trials")


def main():
    start = time.monotonic()
    print("Python",sys.version,"NumPy",np.__version__,"python-flint",flint.__version__,flush=True)
    doc = json.dumps(dict(prime=P,seed=SEED,tables=[search(2),search(3)]),separators=(",",":"))+"\n"
    if sys.argv[1:]==["--write"]:
        TARGET.write_text(doc)
    elif sys.argv[1:] or doc!=TARGET.read_text():
        raise SystemExit("Run plane_seeds.py --write to regenerate")
    print("seconds",time.monotonic()-start,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=='__main__':
    main()

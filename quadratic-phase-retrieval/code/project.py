"""Tangent Gauss–Newton diagnostics for deleting one of the twelve measurements.

Rows in the original 8D system have been scaled to be Frobenius orthonormal.
After restriction and projection, we whiten the remaining rows again. Positive
output of this multistart test is only a search score, not a lower bound.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import null_space


def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)


def white(rows):
    r,d,_ = rows.shape
    u,s,vt = np.linalg.svd(rows.reshape(r,-1), full_matrices=False)
    assert s[-1]>1e-9
    return vt.reshape(r,d,d)


def minimize(rows, rng, starts, steps):
    m,d,_ = rows.shape
    x=unit(rng.normal(size=(starts,d)))
    y=unit(rng.normal(size=(starts,d)))
    eye=np.eye(m)
    flat=rows.transpose(1,0,2).reshape(d,-1)
    for it in range(steps+1):
        jx=(y@flat).reshape(-1,m,d)
        jy=(x@flat).reshape(-1,m,d)
        b=jx@x[:,:,None]
        f=(b*b).sum(axis=(1,2))
        if it==steps or np.all(f<1e-26):
            break
        jx-=b*x[:,None,:]
        jy-=b*y[:,None,:]
        g=jx@jx.transpose(0,2,1)+jy@jy.transpose(0,2,1)
        h=np.linalg.solve(g+(0.1*f+1e-11)[:,None,None]*eye,b)
        x=unit(x-(jx.transpose(0,2,1)@h)[:,:,0])
        y=unit(y-(jy.transpose(0,2,1)@h)[:,:,0])
    k=f.argmin()
    return f[k], (f<1e-19).mean(), x[k],y[k]


def projective(rng, n, starts, steps):
    record=json.loads((Path(__file__).resolve().parents[1]/'certificates/eight.json').read_text())
    a = np.asarray(record['A'][:12])*np.sqrt(np.array(record['w'][:12])/240)[:,None,None]
    for h in np.eye(8):
        yield '8 to 7',minimize(white(null_space(h[None]).T@a@null_space(h[None])),rng,starts,steps)
    for i in range(n):
        if i < 96:
            h=np.eye(8)[i//12]
            w=np.eye(12)[i%12]
            name='basis'
        elif i < 96+64:
            h=np.eye(8)[(i-96)//8]
            w=np.eye(8)[(i-96)%8]@a@np.eye(8)[(i-96)//8]
            name='tangent'
        else:
            h=unit(rng.normal(size=8))
            w=unit(rng.normal(size=12))
            name='random'
        r=null_space(h[None])
        t=null_space(w[None])
        b=(t.T@a.reshape(12,-1)).reshape(11,8,8)
        yield name,minimize(white(r.T@b@r),rng,starts,steps)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--trials',type=int,default=1200)
    ap.add_argument('--starts',type=int,default=32)
    ap.add_argument('--steps',type=int,default=27)
    ap.add_argument('--seed',type=int,default=413071)
    p=ap.parse_args()
    print(p)
    rng=np.random.default_rng(p.seed)
    by={}
    for name,(v,f,x,y) in projective(rng,p.trials,p.starts,p.steps):
        by.setdefault(name,[]).append((v,f))
        if v>1e-12 and name!='8 to 7':
            print('investigate',name,len(by[name]),v)
    for k,data in by.items():
        arr=np.array(data)
        print(k,len(arr),'range of observed minimum squared outputs',arr[:,0].min(),arr[:,0].max(),
              'fraction of restarts below 1e-19',arr[:,1].mean())
    print('Numerical diagnostic only. No nonexistence conclusion.')


if __name__=='__main__':
    main()

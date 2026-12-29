"""Construct integer full cubic jets. Search for explicit nonzero minors."""
import argparse
import ctypes
from hashlib import shake_256
from itertools import combinations
import json
from math import prod
from pathlib import Path

import numpy as np
from census import minimal, width, excluded

P=251
def factors(dims,r,seed):
    # One pivot (first coordinate 1) for every ordinary factor.
    raw=shake_256(repr((dims,r,seed)).encode()).digest((r-2)*(width(dims)-1))
    vals=iter(b%P for b in raw)
    return [[[1]+[next(vals) for _ in range(q-1)] for q in dims] for _ in range(r-2)]

def make_matrix(dims,r,fs):
    # W+ transposed; h=0 first and canonical tangent velocity in all modes.
    N=prod(dims)
    D=r*width(dims)
    out=np.zeros((D,N),dtype=np.uint32)
    steps=[prod(dims[j+1:]) for j in range(len(dims))]
    t=0
    out[t,0]=1
    t+=1
    for d,z in zip(dims,steps):
        for q in range(1,d):
            out[t,z*q]=1
            t+=1
    for d,z in zip(dims,steps):
        for q in range(1,d):
            for w in steps:
                if z!=w:
                    out[t,z*q+w]=1
            t+=1
    for tri in combinations(steps,3):
        out[t,sum(tri)]=1
    t+=1
    for term in fs:
        val=np.array([1],dtype=np.uint32)
        for factor in term:
            val=np.multiply.outer(val,np.asarray(factor,dtype=np.uint32)).ravel()%P
        out[t,:]=val
        t+=1
        for d,z in zip(dims,steps):
            sub=out[t:t+d-1,:].reshape(d-1,N//d//z,d,z)
            idx=np.arange(d-1)
            sub[idx,:,idx+1,:]=val.reshape(-1,d,z)[:,0,:]
            t+=d-1
    if t!=D: raise ArithmeticError('Unexpected column count')
    return out

def search(lib,dims,r):
    for seed in range(32):
        fs=factors(dims,r,seed)
        A=make_matrix(dims,r,fs)
        D,N=A.shape
        pivots=np.empty(D,dtype=np.int32)
        value=lib.find_minor(A.ctypes.data,D,N,pivots.ctypes.data)
        if value==D:
            rows=list(range(N))
            for j,i in enumerate(pivots.tolist()):
                rows[j],rows[i]=rows[i],rows[j]
            return dict(dims=dims,r=r,seed=seed,ordinary=fs,omit=sorted(rows[D:]))
    raise ValueError((dims,r,'no strong jet found after 32 trials'))

def getlib(path):
    lib=ctypes.CDLL(str(Path(path).resolve()))
    lib.find_minor.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
    lib.find_minor.restype=ctypes.c_int
    return lib

def main():
    from census import requests
    parser=argparse.ArgumentParser()
    parser.add_argument('library')
    parser.add_argument('--output',type=Path,default=Path('certificates.jsonl'))
    parser.add_argument('--last',type=int,default=40)
    parser.add_argument('--cap',type=int,default=1024)
    args=parser.parse_args()
    lib=getlib(args.library)
    cases=requests(args.last,args.cap)
    print('Requested',len(cases),'with',sum(prod(d)**3 for d,r in cases)//10**9,'cubic gigacells',flush=True)
    with args.output.open('w') as out:
        for i,(dims,r) in enumerate(cases):
            z=search(lib,dims,r)
            print(json.dumps(z,separators=(',',':')),file=out)
            if i%25==0 or i+1==len(cases):
                print(i+1,dims,r,z['seed'],flush=True)
                out.flush()
if __name__=='__main__':
    main()

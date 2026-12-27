import json
from pathlib import Path
import itertools
import numpy as np
import ctypes as ct
from random import Random
import sys
from collections import Counter
lib=ct.CDLL(str(Path(__file__).resolve().with_name("libjets.dylib")))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
inds=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
lib.run.argtypes=[ct.c_int,inds,inds,ct.c_int,ct.c_int,arr,arr,arr,arr]
lib.run.restype=None

def charts(m,target):
 def rec(ds,ops,n):
    rem=m-len(ops)
    if rem==0:
       if ds[-1]>=target and ds[-1]<=m*m and n>=ds[-1]-m-1: yield ds,ops,n
       return
    for i,j in itertools.combinations_with_replacement(range(1,len(ds)),2):
       d=ds[i]+ds[j]
       if d<=ds[-1] or d>m*m or d*2**(rem-1)<target: continue
       if n+i+j-2+(rem-1)*(m+len(ops))<max(d,target)-m-1: continue
       yield from rec(ds+[d],ops+[(i,j)],n+i+j-2)
 yield from rec([0,1],[],0)

class Problem:
 def __init__(self,ds,ops,n):
    self.ops=ops
    self.ds=ds
    self.m=len(ops)
    self.n=n
    self.d=ds[-1]
    self.rows=self.d-self.m-1
    self.l=np.asarray([i for i,j in ops],dtype=np.int32);self.r=np.asarray([j for i,j in ops],dtype=np.int32)
 def calc(self,z,p=0):
    out=np.zeros(self.rows);J=np.zeros((self.rows,self.n));h=np.zeros(self.m+2)
    lib.run(self.m,self.l,self.r,self.n,p,z,out,J,h)
    return out,J,h
 def rank(self,seed=1,p=101):
    rng=np.random.default_rng(seed)
    z=rng.integers(0,p,self.n).astype(float)
    W=self.calc(z,p)[1].astype(np.int64)%p
    r=0;cols=[]
    for i in range(self.n):
       idx=np.flatnonzero(W[r:,i])
       if not len(idx): continue
       ii=r+idx[0]
       W[[r,ii]]=W[[ii,r]]
       W[r]=W[r]*pow(int(W[r,i]),-1,p)%p
       W[r+1:]=(W[r+1:]-np.outer(W[r+1:,i],W[r]))%p
       r+=1;cols.append(i)
       if r==self.rows: break
    return cols

if __name__=='__main__':
 m=int(sys.argv[1]); threshold=int(sys.argv[2]);counts=Counter();good=Counter()
 with open(f"charts{m}.jsonl","w") as out:
  for ds,ops,n in charts(m,threshold):
    p=Problem(ds,ops,n)
    counts[p.d]+=1
    if len(p.rank())==p.rows or len(p.rank(2))==p.rows:
      print(json.dumps([ds,ops,n]),file=out,flush=True)
      good[p.d]+=1
 print("counts",sorted(counts.items()));print("good",sorted(good.items()))

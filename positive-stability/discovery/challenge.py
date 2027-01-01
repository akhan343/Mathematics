"""Retry partial winners with many fresh subsets. Stop at a negative minor."""
from time import perf_counter
from itertools import combinations
import ast,re
import numpy as np
from mpmath import mp
mp.dps=90
for line in open("logs/active.txt"):
    pair=re.findall(r'\((-?[.0-9e+\-]+), \(',line)
    if len(pair)!=2 or min(map(float,pair))<=0: continue
    start=perf_counter()
    n,seed,it=map(int,line.split()[:3])
    rng=np.random.default_rng(n*100+seed)
    x=ast.literal_eval('['+line.split('[')[-1])
    k=n//2
    V=np.exp(2j*np.pi/n*np.outer(np.arange(n),np.arange(k)+(1-.5*(n%2==0))))
    A=(V@np.diag(np.exp(1j*np.array(x)))@V.conj().T).real*2/n+(n%2)/n
    print('test',n,seed,it,x,flush=True)
    def candidates():
        for m in range(1,n):
            for j in range(1,k+1):
                yield sorted(set((np.arange(j)*m%n).tolist()))
        for _ in range(200):
            yield rng.choice(n,k,replace=False).tolist()
    best=1
    for H in candidates():
        def value(S):
            return min(np.linalg.det(M[np.ix_(S,S)]) for M in (A,A@A))
        p=value(H)
        while True:
            q,S=min((value(J),J) for j in range(n) if (J:=sorted(set(H)^{j})))
            if q>=p:break
            H,p=S,q
        if p<best:
            best=p
            ids=H
        if p<-.00001:break
    print('minimum seen',best,ids,perf_counter()-start,flush=True)
    if best>0: continue
    for power in (1,2):
        def entry(i,j):
            return (n%2+2*sum(mp.cos(2*mp.pi*(i-j)*(l+1-mp.mpf(".5")*(n%2==0))/n+
                power*mp.mpf(str(w))) for l,w in enumerate(x)))/n
        b=mp.matrix([[entry(i,j) for j in ids] for i in ids])
        print('power',power,'det',mp.det(b),flush=True)

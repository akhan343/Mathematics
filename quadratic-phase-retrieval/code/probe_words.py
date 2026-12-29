import numpy as np
import itertools,sys

n=int(sys.argv[1])
d=1<<n
q=np.array([((i& (i>>n))&(d-1)).bit_count()%2 for i in range(d*d)])
V,=np.where(q==1)
B=np.array([[2*q[v^w]-1 for v in V] for w in range(d*d)])
N=len(V);M=d*d
print(n,d,N,M,flush=True)
# fixed subset equal-weight first
for k in [3,5,7,9,11]:
 best=M;bestV=[]
 for i in itertools.combinations(range(1,N),k-1):
    ii=[0]+list(i)
    vals=B[:,ii].sum(axis=1)
    c=np.sum(vals<=0)
    if c<best:
        best=c;bestV=ii
        if c<=24: print('found',ii,V[ii],vals,flush=True);sys.exit(0)
 print('k',k,'best',best,bestV,flush=True)


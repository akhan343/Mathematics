from problem import *
def rank(W,p):
    W=W.copy()
    r=0
    for i in range(W.shape[1]):
       idx=np.flatnonzero(W[r:,i]%p)
       if not len(idx): continue
       ii=r+idx[0]
       W[[r,ii]]=W[[ii,r]]
       W[r]=W[r]*pow(int(W[r,i]),-1,p)%p
       W[r+1:]=(W[r+1:]-np.outer(W[r+1:,i],W[r]))%p
       r+=1
       if r==W.shape[0]: break
    return r
def edim(P,seed=1,p=113):
    rng=np.random.default_rng(seed)
    n=P.d+1
    b=[np.eye(1,n,i,dtype=np.int64)[0] for i in range(2)]
    dims=[]
    for l,r in P.ops:
        def factor(c):
            f=b[c].copy()
            for g in b[1:c]:f+=rng.integers(p)*g
            return f%p
        mul=lambda f,g:np.convolve(f,g)[:n]%p
        f,g=factor(l),factor(r)
        jac=[mul(f,h) for h in b[1:r]]+[mul(g,h) for h in b[1:l]]
        j=np.stack([*b,*jac])
        dims.append(rank(j,p)-len(b))
        b.append(mul(f,g))
    return dims

if __name__=='__main__':
 m=int(sys.argv[1]);d=int(sys.argv[2])
 cs=[Problem(*v) for v in map(json.loads,open(f'charts{m}.jsonl')) if v[0][-1]==d]
 for i,p in enumerate(cs):
    e=edim(p)
    print(i,p.ds,e,sum(e)-p.rows)

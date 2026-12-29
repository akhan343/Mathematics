from route import *
from pathlib import Path
import json

def log(S,tree,leaves):
    if tree=='bc':
        assert not deficiency(S)
        return
    if tree in ['num','direct']:
        leaves[S]=tree
        return
    L,u,R,Q=tree
    for T,U in zip(children(S,sides(S,L),*u),(R,Q)):
        log(T,U,leaves)

def all_data(dest,limit=1500):
    seen={}
    for p,n,s in paths():
        if n>limit:continue
        start=time.monotonic()
        D,U,V=route(p,n,s)
        S,T=initial(p,n,s,D)
        key=f'{p}_{n}_{s}'
        dest.joinpath(key+'.json').write_text(json.dumps((D,U,V),separators=(',',':')))
        leaves={}
        log(S,U,leaves)
        log(T,V,leaves)
        seen.update(leaves)
        if leaves:
            dims=[comb(sum(r[:2]),r[0]) for r in leaves]
            print(key,len(leaves),len(seen),max(dims),sum(int(x=='direct') for x in leaves.values()),flush=True)
        elif n%20==0:
            print('done',p,n,s,round(time.monotonic()-start,3),flush=True)
    return seen

if __name__=='__main__':
    dest=Path('certificates/orbits')
    dest.mkdir(exist_ok=True)
    inv=all_data(dest,int(sys.argv[1]) if len(sys.argv)>1 else 1500)
    print('unique',len(inv),'bad',sum(v=='direct' for v in inv.values()))
    print(Counter((S[0],sum(S[:2])) for S in inv))


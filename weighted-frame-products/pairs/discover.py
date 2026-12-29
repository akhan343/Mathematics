"""Eight equations for products of two skew cores. Numerical discovery only."""
import csv, json, sys
from pathlib import Path
from math import isqrt
from collections import Counter
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'orbits'))
from search import solve_system

# The general solver pairs conjugate labels consecutively.
permutation = (0,1,2,3,6,4,8,5,7)
def count(n,t,i,j):
    if not t:
        return (1 if not i else 2*n+1) if i==j else 0
    if not i:
        return int(j==3-t)
    if not j:
        return int(i==t)
    return n+int(i==3-t and j==t)

def solve(p,q):
    m,n=(p-3)//4,(q-3)//4
    assert 4*m+3==p and 4*n+3==q
    edges=[]
    for t in (1,3,4,5):
        f=Counter()
        for u,i in enumerate(permutation):
            for v,j in enumerate(permutation):
                w=count(m,t//3,i//3,j//3)*count(n,t%3,i%3,j%3)
                if w:
                    f[u,v]=w
        assert sum(f.values())==p*q
        edges.append(f)
    r=solve_system(p*q,edges)
    ans=dict(m=m,n=n,D=r['D'],E=r['E'])
    for key in ['ar','ai','br','bi','A','B']:
        ans[key]=[r[key][permutation.index(i)] for i in range(9)]
    return ans

def primes(k):
    return all(k%j for j in range(2,isqrt(k)+1))
def targets():
    with (here.parent/'catalogue'/'dimensions.csv').open() as f:
        for row in csv.DictReader(f):
            if row['proof']:
                continue
            d=int(row['d'])
            for p in range(3,isqrt(d)+1,4):
                q,r=divmod(d,p)
                if r==0 and q%4==3 and primes(p) and primes(q):
                    yield p,q
if __name__=='__main__':
    candidates=list(targets())
    print(len(candidates),'candidate pairs')
    for p,q in candidates:
        if len(sys.argv)>1 and str(p*q) not in sys.argv[1:]:continue
        ans=solve(p,q)
        (here/f'{p*q}.json').write_text(json.dumps(ans,indent=1)+'\n')

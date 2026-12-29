"""Stream integer sparse terms of the Plücker sums and the *full* Jacobian.

Each JSON line [row,col,coefficient,monomial] has col=-1 for a value term,
otherwise col differentiates that variable. Frame variable ids agree with the
certificate format. No generation of dense arrays or formula parsing.
"""
from itertools import combinations, permutations
from math import prod
import argparse
import json

def terms(p,n,s):
    if not (1<=p<=n and s>=1): raise ValueError("need 1<=p<=n and s>=1")
    for a,subset in enumerate(combinations(range(n),p)):
        for sigma in permutations(range(p)):
            sign=(-1)**sum(sigma[i]>sigma[j] for i in range(p) for j in range(i+1,p))
            for j in range(s):
                key=tuple((j*p+l)*n+subset[sigma[l]] for l in range(p))
                yield a,-1,sign,key
                for l,c in enumerate(key):
                    yield a,c,sign,key[:l]+key[l+1:]

def evaluate(p,n,s,values):
    entries={}
    for a,c,v,key in terms(p,n,s):
        entries[a,c]=entries.get((a,c),0)+v*prod(values[i] for i in key)
    return {k:v for k,v in entries.items() if v}

def check():
    # Literal differentiation at 0 and via f(x+e_c)-f(x) agree since
    # the coordinates are multilinear. Includes all four exceptional formats.
    for p,n,s in [(3,7,3),(3,9,4),(4,8,3),(4,8,4),(3,10,5),(5,10,1)]:
        x=[(7*i*i+5*i+3)%29-14 for i in range(p*n*s)]
        out=evaluate(p,n,s,x)
        values=[r for r in terms(p,n,s) if r[1]==-1]
        for c in range(len(x)):
            y=x.copy()
            y[c]+=1
            diff={}
            for a,_,sg,key in values:
                if c in key:
                    diff[a]=diff.get(a,0)+sg*(prod(y[t] for t in key)-prod(x[t] for t in key))
            assert all(diff.get(i,0)==out.get((i,c),0) for i,_ in enumerate(combinations(range(n),p)))
        print("multilinearity OK",p,n,s,len(out))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions",type=int,nargs="*")
    parser.add_argument("--test",action="store_true")
    args=parser.parse_args()
    if args.test:check()
    elif len(args.dimensions)==3:
        for t in terms(*args.dimensions):print(json.dumps(t))
    else:parser.error("provide p n s or --test")

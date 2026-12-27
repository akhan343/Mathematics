"""Exact decisions at one for the strongest floating runs.
Interpret every finite binary64 entry as an exact rational, renormalizing weights.
Report rigorous dyadic intervals for the excess of the best score over one.
"""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations
from make import integers,obstruction,pivot,gram
from search import search
from verify import psd
from pathlib import Path
import json

def replay(n,r,wt,seed):
    val,_,_,_,B,w=search(n,r,seed,wt)
    A=integers(B.tolist())
    t=[Q(float(x)) for x in w]
    M=lcm(*(x.denominator for x in t))
    weights=[int(M*x) for x in t]
    D=sum(weights)
    if not all(x>0 for x in weights):
        raise ValueError('weight sign')
    G=[[sum(d*a[i]*a[j] for a,d in zip(A,weights)) for i in range(r)] for j in range(r)]
    if pivot(G)[0]!=1:
        raise ValueError('singular')
    H={s:gram([A[i] for i in s]) for s in combinations(range(n),r)}
    def gap(s,b):
        return [[D*b.denominator*x-b.numerator*y for x,y in zip(row,g)] for row,g in zip(H[s],G)]
    def best(b):
        return next((s for s in H if pivot(gap(s,b))[0]>=0),None)
    lo,hi=Q(1),Q(2)
    while best(hi) is not None:
        hi*=2
    if best(lo) is None:
        if wt:
            raise ArithmeticError('weighted candidate needs separate treatment')
        print(json.dumps(obstruction(A)))
        raise ArithmeticError('strict unweighted candidate')
    for _ in range(76):
        mid=(lo+hi)/2
        if best(mid) is None:
            hi=mid
        else:
            lo=mid
    choice=best(lo)
    if not psd(gap(choice,lo)) or any(psd(gap(s,hi)) for s in H):
        raise ArithmeticError('endpoint mismatch')
    rec=dict(n=n,r=r,weighted=wt,seed=seed,A=A,weights=weights,
             choice=choice,lo=str(lo),hi=str(hi))
    print(n,r,'weighted',wt,'seed',seed,'float',repr(float(val)),
          'excess',str(lo-1),'to',str(hi-1),'choice',choice,flush=True)
    return rec

if __name__=='__main__':
    trials=[(8,3,False,7),(8,4,False,19),(9,3,False,18),(9,4,False,1),
            (6,3,True,4),(12,3,False,10)]
    results=[replay(*row) for row in trials]
    (Path(__file__).resolve().parents[1]/'logs'/'binary64.json').write_text(json.dumps(results,indent=1)+'\n')

"""Verify the exact binary64 run enclosures using only principal minors."""
from verify import psd,subsets,require,determinant,valid_subset
from pathlib import Path
from fractions import Fraction as Q
import json

def run():
    path=Path(__file__).resolve().parents[1]/'logs'/'binary64.json'
    reports=json.loads(path.read_text())
    require(len(reports)==6,'unexpected record count')
    for rec in reports:
        A,w=rec['A'],rec['weights']
        n,r=rec['n'],rec['r']
        require(n==len(w)==len(A) and all(len(row)==r for row in A),'dimensions')
        require(all(type(d) is int and d>0 for d in w),'weight error')
        require(all(type(a) is int for row in A for a in row),'bad input')
        require(rec['weighted'] or min(w)==max(w),'not uniform')
        lo,hi=Q(rec['lo']),Q(rec['hi'])
        require(1<lo<hi and hi-lo==Q(1,2**76),'unexpected interval')
        J=valid_subset(rec['choice'],n,r)
        require(determinant([A[i] for i in J])!=0,'rank')
        def test(S,t):
            H=[[0]*r for _ in range(r)]
            for k,row in enumerate(A):
                m=int(k in S)*t.denominator*sum(w)-w[k]*t.numerator
                for i,x in enumerate(row):
                    for j,y in enumerate(row):
                        H[i][j]+=m*x*y
            return psd(H)
        require(test(J,lo),'bad lower')
        require(not any(test(S,hi) for S in subsets(n,r)),'bad upper')
        print(n,r,'weighted',rec['weighted'],'PASS, best excess approx',format(float(lo-1),'.5g'))
if __name__=='__main__':
    run()

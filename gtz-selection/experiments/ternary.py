"""Certificate of coverage for every rank-three ternary matrix, at arbitrary weights.
No imports from the verifier. Solve the interpolation constraints by rational row reduction.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import argparse
import json

FILE=Path(__file__).resolve().parents[1]/'certificates'/'ternary'/'flags.json'

def interpolate(M):
    rows=[[Q(x) for x in a]+[Q(1)] for a in M]
    for j in range(6):
        i=next((i for i in range(j,6) if rows[i][j]),None)
        if i is None:
            return None
        rows[i],rows[j]=rows[j],rows[i]
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(6):
            if i!=j:
                rows[i]=[a-rows[i][j]*b for a,b in zip(rows[i],rows[j])]
    z=[row[-1] for row in rows]
    d=lcm(*(q.denominator for q in z))
    return [d]+[int(q*d) for q in z]

def positive(a,b,c,d,e,f):
    return a>0 and 4*a*b>d*d and 4*a*b*c+d*e*f-a*f*f-b*e*e-c*d*d>0

def semidefinite(a,b,c,d,e,f):
    return (min(a,b,c)>=0 and a*b>=d*d and a*c>=e*e and b*c>=f*f
            and a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d>=0)

def witness(M):
    def gram(S):
        return [sum(M[k][j] for k in S) for j in range(6)]
    G=[gram(I) for I in combinations(range(6),3)]
    good={}
    for size in range(1,7):
        for J in combinations(range(6),size):
            v=gram(J)
            good[sum(1<<j for j in J)]=sum(1<<k for k,B in enumerate(G)
                if semidefinite(*(size*x-y for x,y in zip(B,v))))
    answer=[]
    for p in permutations(range(6)):
        choices=(1<<20)-1
        used=0
        for j in p:
            used|=1<<j
            choices&=good[used]
        if not choices:
            raise ValueError(('uncovered chain',M,p))
        answer.append(chr(65+(choices&-choices).bit_length()-1))
    return ''.join(answer)

def generate():
    L=[v for v in product([-1,0,1],repeat=3) if v>(0,0,0)]
    entries=[]
    for I in combinations(range(len(L)),6):
        M=[[x*x,y*y,z*z,x*y,x*z,y*z] for x,y,z in (L[i] for i in I)]
        z=interpolate(M)
        codes=witness(M) if z and positive(*z[1:]) else ''
        entries.append([I,z,codes])
    return entries

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    check=parser.parse_args().check
    entries=generate()
    data=('['+',\n'.join(json.dumps(record,separators=(',',':')) for record in entries)+']\n').encode()
    if check:
        if FILE.read_bytes()!=data:
            raise ValueError('file differs from regeneration')
    else:
        FILE.parent.mkdir(exist_ok=True)
        FILE.write_bytes(data)
    print('supports',len(entries),'singular',sum(z is None for _,z,_ in entries),
          'positive',sum(bool(c) for _,_,c in entries),'chains',sum(len(c) for _,_,c in entries))

"""Exact integer LDL tests, including singular pivots. No numerical libraries."""
from itertools import combinations, product
from fractions import Fraction as Q
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import argparse
import json

OUT = Path(__file__).resolve().parents[1] / 'certificates'

def gram(A):
    cols = list(zip(*A))
    return [[sum(x*y for x,y in zip(a,b)) for b in cols] for a in cols]

def primitive(v):
    L = lcm(*(Q(x).denominator for x in v))
    a = [int(L*x) for x in v]
    g = reduce(gcd,a)
    return [x//g for x in a]

def pivot(M):
    """Return (-1,negative vector), (0,null vector for PSD), or (1,None)."""
    if not M:
        return 1,None
    p, *a = M[0]
    if p<0:
        return -1,[1]+[0]*len(a)
    if p==0:
        for j,x in enumerate(a,1):
            if x:
                v = [0]*len(M)
                v[j] = 1
                v[0] = -(1+abs(M[j][j]))*(1 if x>0 else -1)
                return -1,v
        sign,v = pivot([row[1:] for row in M[1:]])
        if sign<0:
            return -1,[0]+v
        return 0,[1]+[0]*len(a)
    S = [[p*M[i+1][j+1]-a[i]*a[j] for j in range(len(a))] for i in range(len(a))]
    sign,v = pivot(S)
    if sign==1:
        return sign,None
    return sign,primitive([-sum(x*y for x,y in zip(a,v))]+[p*y for y in v])

def integers(A):
    L=lcm(*(Q(x).denominator for row in A for x in row))
    return [[int(L*Q(x)) for x in row] for row in A]

def problem(A):
    A=integers(A)
    n,r=len(A),len(A[0])
    G=gram(A)
    if pivot(G)[0]!=1:
        raise ValueError('rank deficient')
    records=[(I,gram([A[i] for i in I])) for I in combinations(range(n),r)]
    def at(H,t):
        M=[[n*t.denominator*x-t.numerator*y for x,y in zip(a,b)] for a,b in zip(H,G)]
        return pivot(M)
    return A,records,at

def obstruction(A):
    """If successful, an all-subsets strict RA-18 obstruction at the exact target."""
    A,records,at=problem(A)
    out=[]
    for I,H in records:
        s,v=at(H,Q(1))
        if s>=0:
            return None
        out.append([I,v])
    return dict(kind='strict',A=A,probes=out)

def bound(A):
    A,records,at=problem(A)
    def feasible(t):
        return next((I for I,H in records if at(H,t)[0]>=0),None)
    n=len(A)
    if feasible(Q(1)) is None:
        return obstruction(A)
    lo,hi=Q(1),Q(n)
    for _ in range(18):
        mid=(lo+hi)/2
        if feasible(mid) is None:
            hi=mid
        else:
            lo=mid
    if all(at(H,lo)[0]<=0 for _,H in records):
        hi=lo
    return dict(kind='bounds',A=A,lower=str(lo),upper=str(hi),choice=feasible(lo),
                probes=[[I,at(H,hi)[1]] for I,H in records])

def det3(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def hyper():
    rows=[]
    for k in range(1,40):
        for x,y,z in product(range(-k,k+1),repeat=3):
            if max(abs(x),abs(y),abs(z))!=k or x*x+y*y-z*z!=1:
                continue
            if (x,y,z)<=(0,0,0):
                continue
            if all(det3([a,b,[x,y,z]]) for a,b in combinations(rows,2)):
                rows.append([x,y,z])
                if len(rows)==9:
                    return rows
    raise ValueError('insufficient points')

def join(A,index,local):
    return [row+[0] for j,row in enumerate(A) if j!=index]+[
        [u*x for x in A[index]]+[v] for u,v in local]

def examples():
    Q3=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]]
    H=hyper()
    mix=[[1,1],[2,-1],[1,3]]
    B=join([[1,0],[0,1],[1,1],[1,-2]],2,mix)
    C=join(B,2,mix)
    D=join(B,2,mix+[[3,1]])
    yield 'simplex83',Q3*2
    yield 'hyper83',H[:8]
    yield 'glue84',C
    yield 'hyper93',H
    yield 'glue94',D
    yield 'graph126',[[int(i==a)+int(i==b) for i in range(6)]
                      for a in range(3) for b in range(3,6)]+[
                         [1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]]
    yield 'binary128',lift([[1,0],[0,1],[1,1]]*2,[[1,1],[1,-1]])
    yield 'three94',lift([[1]]*3,[[1,-3],[1,1],[1,2]])
    yield 'five105',lift([[1]]*2,[[1,j,j*j-2] for j in (-2,-1,0,1,2)])

def lift(A,block):
    n,q=len(A),len(block[0])-1
    return [[b[0]*x for x in row]+[0]*(i*q)+b[1:]+[0]*((n-1-i)*q)
            for i,row in enumerate(A) for b in block]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='compare with stored files without writing')
    args=parser.parse_args()
    generated=set()
    for name,A in examples():
        data=bound(A)
        path=OUT/(name+'.json')
        generated.add(path)
        payload=(json.dumps(data,separators=(',',':'))+'\n').encode('ascii')
        if args.check:
            if path.read_bytes()!=payload:
                raise ValueError('regeneration mismatch at '+str(path))
        else:
            path.write_bytes(payload)
        print(name,len(A),len(A[0]),data['kind'],data.get('lower'),data.get('upper'),len(data['probes']))
    if args.check and generated!=set(OUT.glob('*.json')):
        raise ValueError('unexpected certificates')

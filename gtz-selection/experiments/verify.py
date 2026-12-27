"""Independent exact verifier. No imports from the generator or numerical code."""
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

def require(test,message):
    if not test:
        raise ValueError(message)

def determinant(M):
    # Fraction-free determinant, including row swaps.
    A = [list(row) for row in M]
    n=len(A)
    d=sign=1
    for i in range(n-1):
        p=next((j for j in range(i,n) if A[j][i]),None)
        if p is None:
            return 0
        if p!=i:
            A[i],A[p]=A[p],A[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                q,r=divmod(A[j][k]*A[i][i]-A[i][k]*A[j][i],d)
                require(r==0,'nonexact division')
                A[j][k]=q
        d=A[i][i]
    return sign*A[-1][-1]

def subsets(n,r):
    # Reconstruct all index sets independently by bit masks.
    for mask in range(1<<n):
        if mask.bit_count()==r:
            yield tuple(i for i in range(n) if mask>>i & 1)

def pencil(A,I,t):
    # Integer numerator of n sum_I a a' - t sum_all a a'.
    n,r=len(A),len(A[0])
    coeff=[(n*t.denominator if i in I else 0)-t.numerator for i in range(n)]
    return [[sum(d*v[j]*v[k] for d,v in zip(coeff,A)) for j in range(r)] for k in range(r)]

def psd(M):
    n=len(M)
    for mask in range(1,1<<n):
        s=[j for j in range(n) if mask>>j & 1]
        if determinant([[M[i][j] for j in s] for i in s])<0:
            return False
    return True

def valid_subset(I,n,r):
    require(len(I)==r and all(type(i) is int and 0<=i<n for i in I)
            and sorted(set(I))==list(I),'invalid subset')
    return tuple(I)

def check(data):
    A=data['A']
    n,r=len(A),len(A[0])
    require(0<r<n and all(len(row)==r and all(type(x) is int for x in row)
                          for row in A),'invalid matrix')
    kind=data['kind']
    require(kind in ('strict','bounds'),'unknown certificate kind')
    if kind=='bounds':
        lo,hi=Fraction(data['lower']),Fraction(data['upper'])
        require(0<lo<=hi<=n,'bad interval')
        I=valid_subset(data['choice'],n,r)
        require(psd(pencil(A,I,lo)),'failed lower bound')
    else:
        lo,hi=Fraction(0),Fraction(1)
    probes={}
    for I,v in data['probes']:
        t=valid_subset(I,n,r)
        require(t not in probes,'duplicate subset')
        require(len(v)==r and all(type(x) is int for x in v) and any(v),'invalid probe')
        probes[t]=v
    require(len(probes)==comb(n,r),'missing subset')
    nonsingular=passed=zeros=0
    best=0
    for S in subsets(n,r):
        v=probes.pop(S)
        invertible=determinant([A[i] for i in S])!=0
        nonsingular+=int(invertible)
        e=[sum(row[j]*v[j] for j in range(r))**2 for row in A]
        require(sum(e)>0,'zero total energy')
        t=Fraction(n*sum(e[i] for i in S),sum(e))
        require(t<=hi and (lo==hi or t<hi),'invalid upper probe')
        best=max(best,t)
        zeros+=int(t==hi)
        if psd(pencil(A,S,Fraction(1))):
            require(invertible,'singular subset passed')
            passed+=1
    require(nonsingular>0 and not probes,'rank or coverage failure')
    if kind=='strict':
        require(not passed and best<1,'not strict')
    else:
        require(lo<=best,'inconsistent intervals')
    return dict(n=n,r=r,sets=comb(n,r),bases=nonsingular,pass_one=passed,
                upper_ties=zeros,lower=str(lo),upper=str(hi),kind=kind)

def check_hyper(A):
    # Check full spark and count independent six-row lifted designs.
    for x,y,z in A:
        require(x*x+y*y-z*z==1,'wrong quadric')
    V=[[x*x,y*y,z*z,x*y,x*z,y*z] for x,y,z in A]
    for I in subsets(len(A),3):
        require(determinant([A[i] for i in I]),'dependent triple')
    return sum(determinant([V[i] for i in I])!=0 for I in subsets(len(A),6))

if __name__=='__main__':
    paths=list(map(Path,sys.argv[1:])) or sorted((Path(__file__).resolve().parents[1]/'certificates').glob('*.json'))
    require(paths,'no inputs')
    total=0
    for path in paths:
        data=json.loads(path.read_text())
        report=check(data)
        if path.name.startswith('hyper'):
            report['independent_sextuples']=check_hyper(data['A'])
        total+=report['sets']
        print(path.stem,' '.join(f'{k}={v}' for k,v in report.items()))
    print('checked',len(paths),'certificates covering',total,'subsets')

"""Small exact regression, independent polynomial interpolation and negative controls."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from copy import deepcopy
import json
import sys
from replay import library, check, require

def outer(v):
    return [prod(t) for t in product(*v)]

def sub(v,w):
    return [i-j for i,j in zip(v,w)]

def derivative_vectors(x):
    for j,w in enumerate(x):
        for k in range(1,len(w)):
            v=deepcopy(x)
            v[j][k]+=1
            yield sub(outer(v),outer(x))

def interpolate(values,power):
    """Return the coefficient of z^power by Lagrange interpolation at 0..d."""
    coeff=[]
    for i in range(len(values)):
        q=[Q(1)]
        for j in range(len(values)):
            if i==j: continue
            q=[(a-j*b)/(i-j) for a,b in zip([Q(0)]+q,q+[Q(0)])]
        coeff.append(q[power])
    return [sum(x*y for x,y in zip(a,coeff)) for a in zip(*values)]

def finite_difference_matrix(cert):
    dims=cert['dims']
    d=len(dims)
    f=lambda t:[[1,t]+[0]*(q-2) for q in dims]
    cols=[outer(f(0)),*derivative_vectors(f(0))]
    points=[list(derivative_vectors(f(t))) for t in range(d+1)]
    cols+=[interpolate(v,1) for v in zip(*points)]
    cols+=[interpolate([outer(f(t)) for t in range(d+1)],3)]
    for ordinary in cert['ordinary']:
        cols.extend([outer(ordinary),*derivative_vectors(ordinary)])
    require(all(int(x)==x for a in cols for x in a),'noninteger interpolation')
    skip=set(cert['omit'])
    return [list(map(int,a)) for i,a in enumerate(zip(*cols)) if i not in skip]

def bareiss(A):
    sign=1
    prev=1
    n=len(A)
    for k in range(n-1):
        p=next((i for i in range(k,n) if A[i][k]),None)
        if p is None: return 0
        if p!=k:
            A[k],A[p]=A[p],A[k]
            sign*=-1
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r=divmod(A[i][j]*pivot-A[k][j]*A[i][k],prev)
                require(r==0,'non-exact division')
                A[i][j]=q
        prev=pivot
    return sign*A[-1][-1]

def main():
    f=library(sys.argv[1])
    certs=[json.loads(line) for line in Path('certificates.jsonl').read_text().splitlines()]
    selected=[z for z in certs if prod(z['dims'])<=81]
    require(len(selected)>=5,'too few small cases')
    for z in selected:
        dims,r,D,residue=check(f,z)
        value=bareiss(finite_difference_matrix(z))
        require(value%251==residue, 'determinant disagreement')
        print('x'.join(map(str,dims)),r,D,residue,value)
    trial=deepcopy(next(z for z in selected if z['r']>=4))
    trial['ordinary'][1]=trial['ordinary'][0]
    require(bareiss(finite_difference_matrix(trial))==0,'corruption unexpectedly valid')
    try: check(f,trial)
    except ValueError as ex:
        require('code=0' in str(ex),'wrong failure')
        print('Rejected repeated point with zero determinant.')
    else: raise ValueError('accepted repeated point')
    z=deepcopy(selected[-1])
    z['omit'].append(0)
    try: check(f,z)
    except ValueError as ex:
        require('minor size' in str(ex),'wrong failure')
        print('Rejected incorrect minor size.')
    else: raise ValueError('accepted corrupted minor')
    # At rank three in (2,2,2,2) the known defect rules out full rank.
    # Check this example directly for one sample, over the integers.
    ex={'dims':[2]*4,'r':3,'ordinary':[[[1,a] for a in (2,3,5,7)]],'omit':[0]}
    for missing in range(16):
        ex['omit']=[missing]
        require(bareiss(finite_difference_matrix(ex))==0,'bad excluded example')
    print('All 16 maximal minors vanished in the excluded 2x2x2x2 example.')
if __name__=='__main__':
    main()

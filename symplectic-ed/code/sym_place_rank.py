"""Projective rank strata at the marked SP03 datum, in characteristic 1009.

Each relation is homogeneous in the 32 coordinates left by the orbit equations.
The three signs preserve the ideal, so a character component of a minor is an
allowed relation. All matrix computations use exact residues.
"""
from itertools import combinations, combinations_with_replacement, product
import io
import os
from pathlib import Path
import platform
import sys
import subprocess
from tempfile import TemporaryDirectory
import flint
from functools import reduce
from operator import xor
import numpy as np
from sym_rank import DATA, M, p, require, slice_basis


def matrix(rows):
    return M(np.asarray(rows, dtype=np.int64).tolist(), p)


def array(a):
    return np.asarray(a.tolist(), dtype=np.int64)


def setup():
    _, basis, color = slice_basis(DATA['marked'])
    basis = np.array([array(a) for a in basis])
    jmat = np.zeros((8, 8), dtype=np.int64)
    for i in range(8):
        jmat[i, i ^ 4] = 1 if i < 4 else -1

    def form(x):
        a = x.T @ x @ jmat
        return (x.T @ jmat @ x - a - a.T) % p

    def f(x):
        return np.stack((form(x), form(x.T))).ravel()

    square = [f(x) for x in basis]
    pairs = list(combinations_with_replacement(range(32), 2))[::-1]
    quad = np.array([square[i] if i == j else
                     f(basis[i]+basis[j])-square[i]-square[j] for i,j in pairs]).T % p
    require(matrix(quad).rank() == 95, 'leading quadratic rank')
    return basis, color, pairs, quad


def minor_pencil(basis, cols, oldwords, oldcoefs, d):
    # Laplace expansion in the first row. A repeated variable is removed
    # once, with no multiplicity factor for an ordinary monomial coefficient.
    new = list(combinations(range(8), d))
    old = {k:i for i,k in enumerate(combinations(range(8), d-1))}
    oldids = {w:i for i,w in enumerate(oldwords)}
    a = np.array([u[0] for u in new])
    b = np.array([old[u[1:]] for u in new])
    tails = [(np.array([v[k] for v in new]),
              np.array([old[v[:k]+v[k+1:]] for v in new]))
             for k in range(d)]
    size = len(new)
    elem = np.zeros((len(cols),size,size), dtype=np.int64)
    for l,w in enumerate(cols):
        for t in sorted(set(w)):
            v = list(w)
            v.remove(t)
            sub = oldcoefs[oldids[tuple(v)]]
            for k,(r,s) in enumerate(tails):
                elem[l] += (-1)**k * basis[t,a[:,None],r] * sub[b[:,None],s]
    return elem % p


def profile(rows):
    keep = np.any(rows, axis=1)
    m = matrix(rows[keep])
    r,k = m.rref()
    a = array(r)[:k]
    piv = np.argmax(a != 0, axis=1)
    require(sorted(set(piv.tolist())) == piv.tolist(), 'pivot order')
    free = np.setdiff1d(np.arange(m.ncols()), piv)
    out = np.zeros((m.ncols(),len(free)), dtype=np.int64)
    out[free] = np.eye(len(free), dtype=np.int64)
    out[piv] = -a[:,free] % p
    if len(free):
        require(m*matrix(out) == M(m.nrows(), len(free), p),'normal form')
    return free,out


def grades(cols, colors):
    return np.array([reduce(xor, (colors[i] for i in w)) for w in cols])


def prolong(quad, pairs, cols, color, target):
    # Only the prescribed character columns are created.
    ids = {w:j for j,w in enumerate(cols)}
    pcol = grades(pairs, color)
    rows = []
    for i,ci in enumerate(color):
        mask = np.flatnonzero(pcol == (ci ^ target))
        r = np.zeros((len(quad),len(cols)),dtype=np.int64)
        r[:,[ids[tuple(sorted((i,)+pairs[j]))] for j in mask]] = quad[:,mask]
        rows.append(r[np.any(r, axis=1)])
    return np.concatenate(rows)


def cubic(bound=2):
    basis, color, pairs, quad = setup()
    minors = minor_pencil(basis, pairs, [(i,) for i in range(32)], basis, 2)
    if bound == 1:
        quad = np.concatenate((quad, minors.reshape(len(pairs),-1).T))
    sectors = sorted(set(color))
    require(sectors == [0,2,8,10,16,18,24,26],'sectors')
    free, _ = profile(quad)
    words2 = [pairs[i] for i in free]
    echelon,k = matrix(quad).rref()
    quad = array(echelon)[:k]
    cols3 = list(combinations_with_replacement(range(32),3))[::-1]
    col3 = grades(cols3,color)
    words3 = []
    normal = {}
    require(len(words2)==(2 if bound==1 else 433),'quadratic size')
    print('rank at most',bound,'degree 2',len(words2),flush=True)
    for c in sectors:
        cols = [cols3[i] for i in np.flatnonzero(col3 == c)]
        rows = prolong(quad,pairs,cols,color,c)
        if bound == 2:
            extra = minor_pencil(basis,cols,pairs,minors,3)
            rows = np.concatenate((rows,extra.reshape(len(cols),-1).T))
        free,out = profile(rows)
        words3 += [cols[i] for i in free]
        normal.update(zip(cols,out))
        print('color',c,'degree 3',len(cols),'free',len(free),flush=True)
    require(all(w[1:] in words2 for w in words3),'suffix basis')
    require(len(words3)==(0 if bound==1 else 905),'cubic size')
    print('rank at most',bound,'degree 3',len(words3),flush=True)
    return words2, words3, normal, color


def next_degrees(words2,words3,normal,color,last=7,expected=(75,48,48,48)):
    src = Path(__file__).with_name('sym_place_next.cpp')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'next'
        compiler = os.getenv('CXX','c++')
        print(subprocess.check_output([compiler,'--version'],text=True).splitlines()[0],flush=True)
        libs = ['-framework','Accelerate'] if sys.platform=='darwin' else ['-lblas']
        subprocess.run([compiler,'-O3','-std=c++17',str(src),*libs,'-o',str(exe)],check=True)
        buf = io.StringIO()
        # The unused 33rd variable is identically zero.
        print(*color,0,file=buf)
        print(len(words2),len(words3),file=buf)
        ids = {w:k for k,w in enumerate(words2)}
        for k,j in words2:
            print(color[k]^color[j],k,j,file=buf)
        for i,j,k in words3:
            print(color[i]^color[j]^color[k],i,ids[j,k],file=buf)
        for i in range(33):
            for j,k in words2:
                if i==32:
                    a = [0]*len(normal[tuple(sorted((0,j,k)))])
                else:
                    a = normal[tuple(sorted((i,j,k)))]
                print(*a,file=buf)
        require(color[0]==0,'dummy character')
        target = Path(tmp)/'table'
        r = subprocess.run([str(exe),str(last),str(target)],input=buf.getvalue(),
                           text=True,stdout=subprocess.PIPE,check=True)
        sizes = [int(l.split()[-1]) for l in r.stdout.splitlines() if l.startswith('degree ')]
        require(tuple(sizes) == expected,'higher degree bounds')
        print('degrees 4 through 7',sizes,flush=True)
        data=np.loadtxt(target,dtype=np.int64,skiprows=1)
        return data.reshape(32,-1,data.shape[1])


def verify_support(tables):
    require(tables.shape == (32,48,48), 'dehomogenization size')
    g=matrix(tables[0]).inv()
    m=[matrix(v)*g for v in tables]
    require(all(x*y==y*x for x,y in combinations(m,2)),'commutation')
    sep=sum((x*(i+1) for i,x in enumerate(m)),0*g)
    chi=sep.charpoly()
    require(chi.gcd(chi.derivative()).degree()==0,'separator')
    print('separating polynomial factor degrees',sorted(f.degree() for f,_ in chi.factor()[1]))
    d,b,_=slice_basis(DATA['marked'])
    o=np.eye(48,dtype=np.int64)
    y=matrix(sum(np.kron(array(x),array(v)) for x,v in zip(b,m)))
    D=matrix(np.kron(array(d),o))
    J=matrix(np.kron(np.block([[np.zeros((4,4),dtype=np.int64),np.eye(4,dtype=np.int64)],
                              [-np.eye(4,dtype=np.int64),np.zeros((4,4),dtype=np.int64)]]),o))
    yt=matrix(sum(np.kron(array(x.transpose()),array(v)) for x,v in zip(b,m)))
    # The block transpose exchanges the two 8-dimensional indices only.
    for X,Y in [(y,yt),(yt,y)]:
        T=X*Y
        require(T*J==J*T,'central relation')
        H=D*X+J*Y*D*J
        vals=[X.rank(),(X*Y).rank(),(X*J*Y).rank(),
              (X*D*X).rank(),H.rank(),(H*H).rank(),(X+469*J*X*J).rank()]
        print('rank checks',vals,flush=True)
        require(vals==[96,0,0,96,192,192,96],'support ranks')
        for scale in [469,-469]:
            Z=X+scale*J*X
            r=Z.rank()
            # Each 2-by-2 minor vanishes in the entire residue algebra.
            a=array(Z)
            u=[[matrix(a[i*48:i*48+48,j*48:j*48+48]) for j in range(8)]for i in range(8)]
            require(all(u[i][k]*u[j][l]==u[i][l]*u[j][k] for (i,j),(k,l) in
                    product(combinations(range(8),2),repeat=2)),'eigenblock minors')
            require(r==48,'rank of the eigenspace projection')
    print('rank-two support passed')

if __name__ == '__main__':
    print(sys.version.split()[0],platform.system(),platform.machine(),'NumPy',np.__version__,
          'python-flint',flint.__version__,flush=True)
    require(p==1009 and (469**2+1)%p==0,'field parameters')
    require(DATA['marked']==(1,5,12,70,23,68,83,37,7,11),'marked datum')
    print('prime',p,'datum',DATA['marked'],flush=True)
    cubic(1)
    verify_support(next_degrees(*cubic(2)))

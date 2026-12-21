"""Reconstruct two rational lines and the two right inverses in Lean.

No continuation or root files are required. Each line gives one regular
seed at its origin. The counts after varying the data use the Lean proofs.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm, prod
from itertools import combinations
import platform
import re
import resource
import sys
import time

import flint
from flint import nmod_mat as Mod

ROOT = Path(__file__).resolve().parents[1]
P = 17


def build(L, q, t, scale, source, write=False):
    L, q = list(map(Q,L)), list(map(Q,q))
    n = len(q)
    a = range(n)
    m = range(2*n)
    assert sum(x*x/y for x,y in zip(q,L)) == -2
    B = [[(L[i] if i==j else 0)+q[i]*q[j] for j in a] for i in a]
    H = [[B[i][j]/(L[i]*L[j]) for j in a] for i in a]
    assert all(sum(B[i][k]*H[k][j] for k in a)==(i==j) for i in a for j in a)
    d = -prod(L)
    u, v = (sum(A[i][i] for i in a) for A in (B,H))
    if n==3:
        assert u == v*d*d
        u -= 1/d
        v -= d
    else:
        assert d==-1 and sum(B[i][i]*B[j][j]-B[i][j]**2 for i,j in combinations(a,2))==0
    diagonal = [u+t/y for y in L]+[v+t*y for y in L]
    direction = [1/y for y in L]+L
    factor = lcm(*(x.denominator for x in direction))
    direction = [int(factor*x) for x in direction]
    assert all(direction)
    X = [[(B if i<n else H)[i%n][j%n] if i//n==j//n else Q(0) for j in m] for i in m]
    def integral(x):
        v = x*scale
        assert v.denominator==1
        return int(v)
    data = list(map(integral,diagonal))
    Z = [list(map(integral,row)) for row in X]
    # Exact integer symplectic identity and constancy along the line.
    def mate(i):
        return (i+n)%(2*n)
    def s(i):
        return 1 if i<n else -1
    for i in m:
        for j in m:
            assert sum(s(k)*Z[k][i]*Z[mate(k)][j] for k in m)==scale**2*s(i)*(mate(i)==j)
            def entry(i,j):
                return -s(j)*(data[i]*Z[i][mate(j)]-sum(Z[k][i]*Z[k][mate(j)] for k in m))
            assert entry(i,j)+entry(j,i)==0
            assert s(j)*direction[i]*Z[i][mate(j)]+s(i)*direction[j]*Z[j][mate(i)]==0
    U = Mod([[data[i]*(i==j) for j in m] for i in m],P)
    Y = Mod(Z,P)
    J = Mod([[s(i)*(mate(i)==j) for j in m] for i in m],P)
    cols = []
    for i in m:
        for j in m:
            A = Mod(2*n,2*n,P)
            A[i,j]=1
            R = ((U-Y).transpose()*A-A.transpose()*Y)*J
            T = Y.transpose()*J*A
            cols.append((T-T.transpose()+R+R.transpose()).entries())
    jac = Mod(cols,P)
    inv = jac.inv()
    assert inv*jac == Mod([[int(i==j) for j in range(len(cols))] for i in range(len(cols))],P)
    packed = sum(int(x)<<(5*i) for i,x in enumerate(inv.entries()))
    def table(A):
        return '!!['+';'.join(','.join(str(integral(x)) for x in row) for row in A)+']'
    def sides(D):
        return 'Sum.elim !'+str(D[:n]).replace(' ','')+' !'+str(D[n:]).replace(' ','')
    content = f"""def dZ : I → ℤ := {sides(data)}
def xZ : Mat {n} ℤ := fromBlocks
    {table(B)} 0 0
    {table(H)}
def r : ℂ := 1/{scale}
def fromZ := Int.castRingHom ℂ
def origin : D := fun i => r * fromZ (dZ i)
def point : ComplexMat {n} := r • fromZ.mapMatrix xZ
def dirZ : I → ℤ := {sides(direction)}
def direction : D := fun i => fromZ (dirZ i)

def reduce17 := Int.castRingHom F
def right : I → I → M := rightInv {packed}
"""
    file = ROOT/'lean'/'SP03'/source
    src = file.read_text()
    if write:
        src = re.sub('def dZ : .*?(?=set_option maxHeartbeats)',content,src,flags=re.S)
        file.write_text(src)
    if content not in src:
        raise RuntimeError(f"certificate mismatch in {file}")
    print(source, 'numerator',data,'denominator',scale,'direction',direction)
    print('Verified the full line over Q and',len(cols),'Jacobian preimages modulo',P,
          'at its origin. Matched Lean input.')


if __name__ == '__main__':
    start = time.monotonic()
    print(platform.platform(),sys.version,'python-flint',flint.__version__)
    sys.set_int_max_str_digits(0)
    build([1,'-1/2','3/2'],[3,'5/2','3/2'],2,120,'PacketSeed.lean')
    build([-1,'-1/2',-3,'-2/3'],[1,'1/2',1,'1/3'],1,324,'QuartetSeed.lean',
          '--write' in sys.argv)
    print('Elapsed seconds',time.monotonic()-start,'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

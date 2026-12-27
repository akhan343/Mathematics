"""Computational angular reduction when a twelve-contact family has a rank-one block."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2faces import integral,box,clip,pairs
from plucker2proof import fourier,PENTA,HEXA,components,add,segment

A3=tuple(range(3))

def vector(i):
    return tuple(int(j==i) for j in range(10))

def combo(*args):
    return tuple(sum(a*t for a,t in zip(args[::2],col)) for col in zip(*args[1::2]))

const=vector(9)
a,b,c=[[vector(3*k+i) for i in A3] for k in A3]


def stems():
    yield False,[(0,0)]
    yield False,[(0,1)]
    for i in A3:
        for j in A3:
            yield True,[(0,i),(1,j)]


def constr(hasX,holes):
    # a_i is normalized arccos(-beta_i), b_i normalized arccos(-alpha_i).
    # c_i is the normalized separation on the opposite pair in X.
    eq=[]
    bound=[]
    for i in A3:
        bound.extend([(a[i],False),(combo(1,b[i],-1,a[i]),True),
                      (combo(1,const,-1,b[i]),False),(c[i],True),(combo(1,const,-1,c[i]),hasX)])
    def triangles(x,y,z):
        return [combo(1,x,1,y,-1,z),combo(2,const,-1,x,-1,y,-1,z),
                combo(1,x,1,z,-1,y),combo(1,y,1,z,-1,x)]
    missing=[]
    if hasX:eq.append(triangles(*c))
    else:missing.append(triangles(*c))
    for i in A3:
        j,k=sorted(set(A3)-{i})
        opts=triangles(a[j],a[k],c[i])
        if (i,i) in holes:
            bound.append((combo(-1,opts[0]),True))
        else:eq.append(opts[:2] if (j,i) in holes and (k,i) in holes else opts[:1])
        for r,s in [(j,k),(k,j)]:
            opts=triangles(b[r],a[s],c[i])
            if (r,i) not in holes:
                eq.append(opts[:2]+opts[3:] if (i,i) in holes else [opts[1],opts[3]])
            else:missing.append(opts)
    return eq,bound,missing


def solve(eq):
    M=[list(map(Q,row)) for row in eq]
    used=[]
    for j in range(9):
        k=len(used)
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None:continue
        M[k],M[i]=M[i],M[k]
        M[k]=[u/M[k][j] for u in M[k]]
        for i in range(len(M)):
            if i!=k and M[i][j]:
                M[i]=[u-M[i][j]*v for u,v in zip(M[i],M[k])]
        used.append(j)
    if any(row[9] for row in M[len(used):]):return
    free=[j for j in range(10) if j not in used]
    return [tuple(-M[used.index(i)][j] if i in used else Q(i==j) for j in free)
            for i in range(10)]


def iter_cells():
    for X,holes in stems():
        eq,bnd,missing=constr(X,holes)
        for system in product(*eq):
            A=solve(system)
            if A is None:continue
            d=len(A[0])-1
            if d>3: raise ArithmeticError(d)
            def subst(v):
                return integral(tuple(sum(u*z for u,z in zip(v,col)) for col in zip(*A)))
            poly=box(d)
            strict=[]
            for test,required in bnd:
                row=subst(test)
                poly=clip(poly,row)
                if required:strict.append(row)
                if not poly:break
            if not poly:continue
            for extra in product(*missing):
                more=[subst(combo(-1,z)) for z in extra]
                part=poly
                for row in more:
                    part=clip(part,row)
                    if not part:break
                if not part:continue
                bary=tuple(map(sum,zip(*part)))
                if any(sum(x*y for x,y in zip(t,bary))<=0 for t in strict+more):continue
                V=[]
                for i,j in pairs:
                    if j<3:V.append(combo(-1,A[9]))
                    elif i<3:V.append(combo(1,A[9],-2,A[j if j-3==i else j-3]))
                    else:V.append(combo(2,A[15-i-j],-1,A[9]))
                vs=tuple(sorted(tuple(Q(x,v[-1]) for x in v[:-1]) for v in part))
                if len(vs)==2 and d==2 and vs[0][0]==vs[1][0]:
                    V=[(y,z+x*vs[0][0]) for x,y,z in V]
                    vs=tuple((v[1],) for v in vs)
                yield X,holes,V,vs


def test_polynomials(V):
    n,_,form=components(V)
    F=[add((4,form(ws))) for ws in PENTA]
    S=add(*[(1,p) for p in F])
    for j,f in enumerate(F):
        yield f'f{j}',n,add((-1,f))
    W=[add((4,F[j]),(4,form(h)),(-1,S)) for j,h in enumerate(HEXA)]
    yield 'w34',n,add((1,W[3]),(1,W[4]))
    for j,w in enumerate(W):
        yield f'w{j}',n,w
    yield fourier(V)


def test(V,vs):
    for lab,n,D in test_polynomials(V):
        try:return lab,segment(D,n,vs)
        except ArithmeticError:pass
    raise ArithmeticError("unresolved cell")


if __name__=='__main__':
    count=Counter()
    total=0
    for X,holes,V,vs in iter_cells():
        mode,n=test(V,vs)
        count[mode]+=1
        total+=n
    print("Rank-one contacts at twelve, cells",sum(count.values()))
    print("Discharged cells",dict(count),"terminal sums",total)

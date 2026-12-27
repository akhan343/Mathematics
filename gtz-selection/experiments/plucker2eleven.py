"""Angular rank-one reduction at eleven contacts."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product,permutations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2faces import box,clip,integral,pairs,vertices,vertex_key,similar


L=(0,1,2)

def families():
    # i,j absent single on S_i and X minus j.
    for b,d in ((1,0),(2,0),(3,0),(2,1),(3,1)):
        for holes in combinations(product(L,repeat=2),b+d-1):
            if d and len({i for i,j in holes})<2:continue
            def images(h):
                for p in permutations(L):
                    if set(p[:b])==set(range(b)):
                        yield tuple(sorted((p[i],p[j]) for i,j in h))
            def unused(h):
                return any(all((i,j) in h for j in L if j!=i) for i in range(b))
            dual=tuple((j,i) for i,j in holes)
            if d and len({i for i,j in dual})<2:continue
            if unused(holes):continue
            choice=list(images(holes))
            if not unused(dual):choice+=list(images(dual))
            if min(choice)==holes:yield b,d,holes


def unit(i):
    return tuple(int(i==j) for j in range(7))


def comb(*args):
    return tuple(sum(k*y for k,y in zip(args[::2],col)) for col in zip(*args[1::2]))


t=[unit(i) for i in L]
one=unit(6)
freq=comb(1,one,-1,t[0],-1,t[1],-1,t[2])


def rhs(k,s):
    return comb(2,t[k]) if s==1 else comb(2,one,-2,t[k])


def rowlist(absent,d,start,flip):
    choices=[k for k in L if k not in absent]
    if not absent:
        for r in product((1,-1),repeat=3):
            if flip and r[0]<0:continue
            if d and len(set(r))>1:continue
            a=comb(r[0],t[0],r[1],t[1],r[2],t[2])
            yield [comb(1,a,-2*r[j],t[j]) for j in L]
    elif len(absent)==1:
        i=absent[0]
        for s,f,p,q in product((1,-1),repeat=4):
            if flip and p<0:continue
            v=[None]*3
            v[i]=unit(start)
            for k,sgn,r in zip(choices,(s,f),(p,q)):
                v[3-i-k]=comb(sgn*r,rhs(k,sgn),-sgn,v[i])
            yield v
    else:
        i,j=absent
        k=choices[0]
        for s,r in product((1,-1),repeat=2):
            if flip and r<0:continue
            v=[None]*3
            v[i]=unit(start)
            v[k]=unit(start+1)
            v[j]=comb(s*r,rhs(k,s),-s,v[i])
            yield v


def matrix_sets(b,d,h):
    m=3
    opts=[]
    for i in L:
        missed=[k for j,k in h if j==i]
        opts.append(list(rowlist(missed,d,m,i==0)))
        m+=len(missed)
    for R in product(*opts):yield R,m


def solve(R,m,b,d):
    eq=[freq] if d else []
    for k in range(b):
        i,j=sorted(set(L)-{k})
        eq.append(comb(1,R[i][k],-1,R[j][k]))
    # Fraction-free row reduction.
    M=list(eq)
    used=[]
    for j in range(m):
        k=len(used)
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None:continue
        M[k],M[i]=M[i],M[k]
        for l in range(len(M)):
            if l!=k and M[l][j]:
                M[l]=comb(M[k][j],M[l],-M[l][j],M[k])
        used.append(j)
    if any(row[-1] for row in M[len(used):]):return
    free=[i for i in range(m) if i not in used]+[6]
    return [tuple(Q(-M[used.index(i)][j],M[used.index(i)][i]) if i in used else Q(i==j)
                  for j in free) for i in range(7)]


def construct(R,m,b,d,h):
    U=solve(R,m,b,d)
    if U is None:return
    dep=len(U[0])-1
    def apply(row):
        terms=[(k,v) for k,v in zip(row,U) if k]
        if not terms:return (Q(0),)*(dep+1)
        return tuple(sum(k*v[j] for k,v in terms) for j in range(dep+1))
    C=U[6]
    T=U[:3]
    Z=[[apply(e) for e in row] for row in R]
    strong=[]
    sides=[]
    def add(row,strict):
        k=integral(row)
        if not any(k[:-1]) and (k[-1]<0 or (strict and not k[-1])):return False
        sides.append(k)
        if strict:strong.append(k)
        return True
    full=any(all((i,j) not in h for j in L) for i in L)
    if not add(apply(freq),not d):return
    for i in L:
        contacts=d+sum((j,i) not in h for j in L)
        must=(d and full) or contacts>=3
        if not add(T[i],must):return
        if not add(comb(1,C,-1,T[i]),must):return
        for j in L:
            count=(j<b and i!=j)+sum((i,s) not in h for s in L if s!=j)
            if not count:raise ArithmeticError("uncovered")
            strict=count>=3 or all((i,s) not in h for s in L)
            if not add(comb(1,C,1,Z[i][j]),strict):return
            if not add(comb(1,C,-1,Z[i][j]),strict):return
    neq=[]
    for j in L:
        for i,k in combinations(L,2):
            if j<b and j not in (i,k):continue
            diff=comb(1,Z[i][j],-1,Z[k][j])
            if not any(diff):return
            neq.append([integral(diff),integral(comb(-1,diff))])
    regions=box(dep)
    for side in sides:
        regions=clip(regions,side)
        if not regions:return
    omit=[]
    for i,k in h:
        j,l=sorted(set(L)-{k})
        opts=[integral(comb(r,Z[i][j],s*r,Z[i][l],-1,apply(rhs(k,s))))
              for r,s in product((-1,1),repeat=2)]
        omit.append(opts)
    def split(poly,strict,opts):
        v=tuple(sum(x) for x in zip(*poly))
        if any(sum(x*y for x,y in zip(e,v))<=0 for e in strict):return
        if opts:
            for branch in opts[0]:
                p=clip(poly,branch)
                if p:yield from split(p,strict+[branch],opts[1:])
        else:
            yield tuple(sorted(tuple(Q(x,v[-1]) for x in v[:-1]) for v in poly))
    V=[]
    for i,j in pairs:
        if j<3:V.append(comb(-1,C))
        elif i<3:V.append(Z[i][j-3])
        else:V.append(comb(1,C,-2,T[9-i-j]))
    for vs in split(regions,strong,omit+neq):yield tuple(V),vs


def catalog(stats=None):
    if stats is None:stats=Counter()
    from math import lcm
    seen={}
    for b,d,h in families():
        stats["families"]+=1
        for R,m in matrix_sets(b,d,h):
            for V,vs in construct(R,m,b,d,h):
                stats["branches"]+=1
                vs0=vertices(V,vs)
                c=lcm(*(x.denominator for v in vs0 for x in v))
                vi=tuple(tuple(int(x*c) for x in v) for v in vs0)
                key=(c,vertex_key(vi))
                group=seen.setdefault(key,[])
                if any(similar(vi,item) for item in group):continue
                group.append(vi)
                stats[b,d,len(vs[0])]+=1
                yield b,d,h,V,vs,vs0




if __name__=="__main__":
    counts=Counter()
    print("Representatives",sum(1 for c in catalog(counts)))
    print(counts)

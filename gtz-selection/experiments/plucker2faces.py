"""Exact angular and pentad tests for thirteen contacts."""
from itertools import combinations, product, permutations
from math import comb, lcm, gcd
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import signs_check as enc
from signcontact import linear_solution

rows=tuple(range(6))
pairs=tuple(combinations(rows,2))


def blocks(F):
    opts=[m for m,h in enc.patterns if (m|h)&F == m]
    for k in range(len(opts)+1):
        for chosen in combinations(opts,k):
            mask=0
            for m in chosen:
                mask |= m
            if mask.bit_count() == 2*k:
                yield list(chosen)+[1<<j for j in enc.bits(F^mask)]


def assignments(family,relations):
    flips={sum(1<<i for i in enc.bits(family) if
               (enc.triples[i]&v).bit_count()%2) for v in range(64)}
    d=family
    while True:
        if all(((d | enc.ONE)&r).bit_count()%2==0 for r in relations):
            if all(d <= d^f for f in flips):
                yield d|enc.ONE
        if not d:
            break
        d=(d-1)&family


def chart(table,family,group,d):
    c=[(e,(r&d).bit_count()%2)
       for j in enc.bits(group) for t,e,r in table[1<<j] if t&(family^group)]
    choices=set()
    for b in range(32):
        if any((b&e).bit_count()%2!=v for e,v in c):
            continue
        masks=[enc.triples[j] for j in enc.bits(group)]
        if group.bit_count()>1:
            masks.append(masks[0]&masks[1])
        choices.add(tuple(tuple((-1)**((b&e).bit_count()) if t&e==e else 0
                               for e in enc.pairs) for t in masks))
    return sorted(choices)


def systems():
    seen=set()
    for absent in enc.subsets(range(20),7):
        family=enc.ALL^absent
        if family in seen:
            continue
        seen.update(enc.orbit(family))
        tests=set()
        for partition in blocks(family):
            eq=[r for b in partition for r in enc.block_rows(family,b)]
            if not enc.feasible(eq):
                continue
            strict=[sum(enc.triples[j]&p==p for j in enc.bits(family))>=2 and
                    not any(b.bit_count()==2 and all(enc.triples[j]&p==p
                                for j in enc.bits(b)) for b in partition)
                    for p in enc.pairs]
            for d in assignments(family,eq):
                local=[chart(enc.charts,family,b,d) for b in partition]
                for chosen in product(*local):
                    grid=tuple(sorted(r for group in chosen for r in group))
                    if grid in tests:
                        continue
                    tests.add(grid)
                    val=linear_solution([list(r) for r in grid])
                    if val is None or any(not any(v[:-1]) and
                         (abs(v[-1])>1 or (strict[i] and abs(v[-1])==1))
                         for i,v in enumerate(val)):
                        continue
                    cols=[j for j in range(15) if any(v[j] for v in val)]+[15]
                    A=tuple(tuple(v[j] for j in cols) for v in val)
                    yield family,tuple(strict),grid,A
    if len(seen)!=comb(20,7):
        raise ArithmeticError("family count")


def integral(row):
    d=lcm(*(x.denominator for x in row))
    v=tuple(int(d*x) for x in row)
    g=gcd(*v) or 1
    return tuple(x//g for x in v)


def box(d):
    return {v+(1,):frozenset(tuple((int(i==j)*(-s)) for j in range(d))+(1,)
                 for i,s in enumerate(v)) for v in product((-1,1),repeat=d)}


def independent(dim,shared):
    if dim==1:
        return True
    if dim==2:
        return bool(shared)
    if dim==3:
        return any(u[p]*v[q]!=u[q]*v[p] for u,v in combinations(shared,2)
                   for p,q in combinations(range(dim),2))
    basis={}
    for u in shared:
        u=list(u[:-1])
        for j,a in basis.items():
            if u[j]:u=[x*a[j]-y*u[j] for x,y in zip(u,a)]
        if any(u):
            basis[next(j for j,x in enumerate(u) if x)]=u
            if len(basis)>=dim-1:return True
    return False

def clip(poly,row):
    d=len(row)-1
    val={v:sum(a*b for a,b in zip(row,v)) for v in poly}
    if min(val.values())>=0:
        return poly
    out={v:c if val[v] else c|{row} for v,c in poly.items() if val[v]>=0}
    for v,t in val.items():
        if t>=0:
            continue
        for w,s in val.items():
            if s<=0:
                continue
            shared=poly[v]&poly[w]
            if not independent(d,shared):
                continue
            new=integral(tuple(s*a-t*b for a,b in zip(v,w)))
            out[new]=out.get(new,frozenset())|shared|{row}
    return out


def admissible(F,strict,grid,A):
    d=len(A[0])-1
    poly=box(d)
    required=[]
    for stiff,a in zip(strict,A):
        for s in (-1,1):
            row=integral(tuple(s*x+int(i==d) for i,x in enumerate(a)))
            poly=clip(poly,row)
            if not poly:return
            if stiff:required.append(row)
    groups=[]
    for t in enc.bits(enc.ALL^F):
        e=[j for j,p in enumerate(enc.pairs) if p&enc.triples[t]==p]
        groups.append([integral(tuple(s*A[e[0]][i]+v*A[e[1]][i]+s*v*A[e[2]][i]-int(i==d)
                                     for i in range(d+1))) for v,s in product((-1,1),repeat=2)])
    def recurse(poly,required,k):
        bary=tuple(sum(c) for c in zip(*poly))
        if any(sum(x*y for x,y in zip(row,bary))<=0 for row in required):return
        if k==len(groups):
            yield tuple(sorted(tuple(Q(x,v[-1]) for x in v[:-1]) for v in poly))
        else:
            for row in groups[k]:
                new=clip(poly,row)
                if new:
                    yield from recurse(new,required+[row],k+1)
    yield from recurse(poly,required,0)

def vertices(A,v):
    return tuple(tuple(sum(a*b for a,b in zip(row,u+(1,))) for row in A) for u in v)


def vertex_key(v):
    return tuple(sorted(tuple(sorted(map(abs,row))) for row in v))


def transforms(poly):
    # Enumerate all isomorphisms. Sign choices factor along a forest.
    for p in permutations(rows):
        ids=[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        yield tuple(tuple(row[i] for i in ids) for row in poly)


def row_agree(src,target,forest):
    for (i,j),a,b in zip(pairs,src,target):
        if abs(a)!=abs(b):
            return False
        if not a: continue
        s=1 if a==b else -1
        u,v=forest[i],forest[j]
        h=s*u[i]*v[j]
        if u is v:
            if h==-1:return False
        else:
            for k,r in v.items():
                forest[k]=u
                u[k]=h*r
    return True


def similar(poly,goal):
    A=tuple(sorted(tuple(map(abs,r)) for r in goal))
    for tr in transforms(poly):
        if tuple(sorted(tuple(map(abs,r)) for r in tr))!=A:continue
        for remap in permutations(goal):
            tree=[{i:1} for i in rows]
            if all(row_agree(a,b,tree) for a,b in zip(tr,remap)):
                return True
    return False


def allgroups(noangle):
    seen={}
    for n,(F,strict,grid,A) in enumerate(systems()):
        if any(not any(r[j] for r in grid) for j in range(15)):
            # No angular restriction applies on an unused edge.
            noangle(n,A)
            continue
        if len(A[0])>4:
            raise ArithmeticError("unexpected dimension")
        for vs in admissible(F,strict,grid,A):
            v=vertices(A,vs)
            common=lcm(*(t.denominator for row in v for t in row))
            vi=tuple(tuple(int(t*common) for t in row) for row in v)
            k=(common,vertex_key(vi))
            old=seen.setdefault(k,[])
            for pack in old:
                if similar(vi,pack[0]):
                    pack[1].append(n)
                    break
            else:
                old.append((vi,[n],A,vs,v))
    if n+1!=386:
        raise ArithmeticError("unexpected number of angle systems")
    return [item for gen in seen.values() for item in gen]


if __name__=='__main__':
    count=Counter()
    for F,strict,grid,A in systems():
        count[len(grid),len(A[0])-1]+=1
    print(count)

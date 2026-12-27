"""Enumerate sign and incidence conditions at twelve rank-two contacts."""
from pathlib import Path
from itertools import combinations,product
from math import comb,lcm
from collections import Counter
from functools import lru_cache
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2faces import (enc,rows,pairs,blocks,linear_solution,admissible,vertices,
                           vertex_key,similar)

from plucker2proof import fourier


def basecases():
    seen=set()
    for absent in enc.subsets(range(20),8):
        family=enc.ALL^absent
        if family in seen:
            continue
        seen.update(enc.orbit(family))
        for partition in blocks(family):
            eq=[r for b in partition for r in enc.block_rows(family,b)]
            if not enc.feasible(eq):
                continue
            strict=[sum(enc.triples[j]&p==p for j in enc.bits(family))>=2 and
                    not any(b.bit_count()==2 and all(enc.triples[j]&p==p
                                for j in enc.bits(b)) for b in partition)
                    for p in enc.pairs]
            yield family,partition,eq,strict

    if len(seen)!=comb(20,8):raise ArithmeticError("family coverage")


def relation_idx(ids):
    desc=sum(i>j for i,j in combinations(ids,2))%2
    bit=enc.tbit(sum(1<<i for i in ids))
    return bit | desc*enc.ONE


def chirotopes():
    signs=[]
    for i in rows:
        for a,b,c,d in combinations([k for k in rows if k!=i],4):
            z=[relation_idx((i,p,q))^relation_idx((i,r,s))
               for p,q,r,s in [(a,b,c,d),(a,c,d,b),(a,d,b,c)]]
            signs.append((z[0]^z[1],z[0]^z[2]))
    fixed=sum(1<<i for i in (0,1,2,3,4,10))
    switches={sum(1<<i for i in enc.bits(fixed) if (enc.triples[i]&b).bit_count()%2)
              for b in range(64)}
    if len(switches)!=64:raise ArithmeticError("row sign action")
    w=enc.ALL^fixed
    while True:
        v=w|enc.ONE
        if all((a&v).bit_count()%2 or (b&v).bit_count()%2 for a,b in signs):
            yield w
        if not w:break
        w=(w-1)&(enc.ALL^fixed)


def dual(v):
    return sum(1<<j for j,t in enumerate(enc.triples)
               if ((v>>(19-j))+sum(enc.bits(t)))%2)


def topes(v):
    tests=[]
    for h in enc.subsets(rows,4):
        rel=sum(1<<i for j,i in enumerate(enc.bits(h))
                if ((enc.tbit(h^(1<<i))&v)>0) ^ (j%2==1))
        tests.append((h,rel))
    return {b for b in range(64) if all((b^r)&h not in (0,h) for h,r in tests)}

@lru_cache(None)
def oriented():
    out=[]
    for v in chirotopes():
        t=topes(v)
        z=topes(dual(v))
        if len(t)!=32 or t&z or len(z)!=32:
            raise ArithmeticError("unexpected chirotope")
        out.append((v,t))
    return out


def charts(F,groups,v,topes_one):
    out=[]
    for group in groups:
        eq=[(e,(r&v).bit_count()%2) for j in enc.bits(group)
            for t,e,r in enc.charts[1<<j] if t&(F^group)]
        choices=set()
        masks=[enc.triples[j] for j in enc.bits(group)]
        valid=[b for b in topes_one if b<32 and all((e&b).bit_count()%2==t for e,t in eq) and
               all((b^m) not in topes_one for m in masks)]
        if not valid:
            return None
        if len(masks)==2:
            masks.append(masks[0]&masks[1])
        for b in valid:
            choices.add(tuple(tuple((-1)**((b&e).bit_count()) if t&e==e else 0
                               for e in enc.pairs) for t in masks))
        out.append(sorted(choices))
    return out


def switched(grid):
    tree=[{v:1} for v in rows]
    ordered=sorted(grid,key=lambda row:tuple(j for j,x in enumerate(row) if x))
    for row in ordered:
        for (i,j),x in zip(pairs,row):
            if not x or tree[i] is tree[j]:
                continue
            left,right=tree[i],tree[j]
            mult=x*left[i]*right[j]
            for k,v in right.items():
                tree[k]=left
                left[k]=mult*v
    signs=[tree[i][i]*tree[j][j] for i,j in pairs]
    return tuple(tuple(a*b for a,b in zip(row,signs)) for row in ordered)


def reduced():
    for F,groups,eq,strict in basecases():
        checked=set()
        choices=(charts(F,groups,v|enc.ONE,t) for v,t in oriented()
                 if all(((v|enc.ONE)&r).bit_count()%2==0 for r in eq))
        for local in choices:
            if local is None:continue
            for chosen in product(*local):
                g=tuple(sorted(r for group in chosen for r in group))
                if g in checked:continue
                checked.add(g)
                key=switched(g)
                if key in checked and key!=g:continue
                checked.add(key)
                yield F,strict,key

def angle12():
    for F,s,g in reduced():
        a=linear_solution([list(row) for row in g])
        if a is None or any(not any(v[:-1]) and (abs(v[-1])>1 or
                    (s[i] and abs(v[-1])==1)) for i,v in enumerate(a)):
            continue
        sel=[j for j in range(15) if any(r[j] for r in a)]+[15]
        A=tuple(tuple(t[j] for j in sel) for t in a)
        yield F,s,g,A

def key(v):
    common=lcm(*(t.denominator for row in v for t in row))
    vi=tuple(tuple(int(t*common) for t in row) for row in v)
    k=(common,vertex_key(vi))
    return k,vi


def batch_cases(counts=None):
    if counts is None:counts=Counter()
    found={}
    extra=[]
    for n,(F,s,g,A) in enumerate(angle12()):
        counts[("systems",len(g),len(A[0])-1)]+=1
        if any(not any(r[j] for r in g) for j in range(15)):
            mode,m,D=fourier(A)
            counts[("uncovered",mode)]+=1
            if D: extra.append((n,F,s,g,A))
            continue
        for vs in admissible(F,s,g,A):
            counts["cells"]+=1
            poly=vertices(A,vs)
            k,vi=key(poly)
            family=found.setdefault(k,[])
            old=next((t for t in family if similar(vi,t[0])),None)
            if old:
                if old[2]!=F:raise ArithmeticError("family mismatch")
                continue
            family.append((vi,n,F,s,g,A,vs,poly))
    return [q for group in found.values() for q in group],extra


if __name__=="__main__":
    counts=Counter()
    cases,unused=batch_cases(counts)
    print("Uniform sign assignments",len(oriented()))
    print(counts)
    print("Cells up to permutation and switching",len(cases))
    print("Unused edge systems to test",len(unused))

"""Exact verification of the rank-one exclusions at eleven contacts."""
from collections import Counter
from itertools import combinations,product
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2eleven import catalog,pairs,L
from plucker2proof import check,add,mul,collect,fourier,components,PENTA,HEXA
from plucker2cells import cell_test,cell_parts,simplex,transform,reordered,interp
from plucker2eleven_data import TESTS


def forms(A):
    """All linear tests have scale 512. The gap has scale 512 squared."""
    n,G,form=components(A)
    X=[add((16,form(w))) for w in PENTA]
    U=[add((4,form(w))) for w in HEXA]
    S=add(*[(1,x) for x in X])
    B=[add((1,S),(-4,x),(-4,h)) for x,h in zip(X,U)]
    C=[]
    for i in range(6):
        # G entries are twice the original cosines.
        terms=[(-1,X[i]),(-2,U[i])]
        for j in range(6):
            if i==j:continue
            z=G[pairs.index(tuple(sorted((i,j))))]
            terms.append((1,mul({e:a//4 for e,a in X[j].items()},mul(z,z,n),n)))
            check(all(a%4==0 for a in X[j].values()),"cycle denominator")
        C.append(collect(add(*terms),n))
    _,m,D=fourier(A)
    check(m==n and D,"expected nonzero gap")
    return n,add((16,D)),X+B+C


def tangent(A,v,d,holes):
    """Verify continuation of all singleton and complementary contacts."""
    check(len(v)==15 and all(type(k)is int for k in v),"direction")
    for e,(i,j) in enumerate(pairs):
        if j<3:check(v[e]==0 and A[e][-1]==-1 and not any(A[e][:-1]),"fixed pair")
    for T in combinations(range(6),3):
        key=[i for i in T if i<3]
        if len(key)>1:continue
        if not key and not d:continue
        if key and (key[0],9-sum(T)+key[0]) in holes:continue
        i,j,k=T
        ids=list(map(pairs.index,((i,j),(i,k),(j,k))))
        for a,b in product((-1,1),repeat=2):
            row=list(zip((a,b,a*b),ids))
            if sum(s*v[e] for s,e in row):continue
            if all(sum(s*A[e][m] for s,e in row)==int(m==len(A[0])-1)
                   for m in range(len(A[0]))):break
        else:raise ArithmeticError(("angular tangent",T))
    augmented=[list(r[:-1])+[Q(j),r[-1]] for r,j in zip(A,v)]
    n,_,form=components(augmented)
    mode,m,D=fourier(augmented)
    check(n==m and n%2==0 and mode=="polynomial","derivative frequencies")
    S=add(*[(4,form(w)) for w in PENTA])
    def evaluate(P,derivative):
        out=Counter()
        for e,c in P.items():
            k,r=divmod(e[-1]+(n//2)*derivative,n)
            out[e[:-2]+(r,)]+=c*(e[-2]**derivative)*((-1)**(k%2))
        return collect(out,n)
    K=add((1,mul(evaluate(S,0),evaluate(D,1),n)),
          (-2,mul(evaluate(D,0),evaluate(S,1),n)))
    return n,collect(K,n)


def check_test(case,test,stats):
    b,d,holes,A,vs,_=case
    if test[0]=='auto':
        mode,n,D=fourier(A)
        stats[mode]+=1
        count=cell_test(D,n,vs)
        check(count>=0,"automatic test")
        return count
    n,D,W=forms(A)
    def item(j):
        check(type(j)is int and 0<=j<len(W),"form index")
        return W[j]
    def product_test(terms):
        parts=[]
        for a,b,x in terms:
            q=Q(x)
            check(q>0,"positive product multiplier")
            parts.append((q,mul(item(a),item(b),n)))
        z=lcm(*(r.denominator for r,p in parts))
        return collect(add((z,D),*[(-int(r*z),p) for r,p in parts]),n)
    def rec(branch,v):
        tag=branch[0]
        stats[tag]+=1
        if tag=="split":
            _,(i,j),left,right=branch
            check(0<=i<j<len(v),"edge")
            md=tuple((x+y)/2 for x,y in zip(v[i],v[j]))
            def child(k):return tuple(md if l==k else y for l,y in enumerate(v))
            return rec(left,child(i))+rec(right,child(j))
        if tag=='sign':
            a=simplex(item(branch[1]),n,v)
            c=simplex(add((-1,item(branch[2]))),n,v)
            check(min(a,c)>=0,"opposing signs")
            return a+c
        if tag=='p':cnt=simplex(product_test(branch[1:]),n,v)
        elif tag=='order':
            _,order,coeff=branch
            check(sorted(order)==list(range(len(v))),"simplex order")
            m,f=transform(product_test(coeff),n,v)
            N,g=reordered(m,f,order)
            cnt=interp(g,N)
        elif tag=='tangent':
            _,direction,p,a,b=branch
            check(type(p)is int and p>0,"gap multiplier")
            m,K=tangent(A,direction,d,holes)
            check(m==n,"derivative scale")
            P=collect(add((p,D),(-p,mul(item(a),item(b),n)),(1,K)),n)
            cnt=simplex(P,n,v)
        else:raise ArithmeticError("unexpected test")
        check(cnt>=0,"positive polynomial")
        return cnt
    parts=list(cell_parts(vs))
    if test[0]=='tree':
        check(len(parts)==len(test)-1,"simplex coverage")
        return sum(rec(t,v) for t,v in zip(test[1:],parts))
    return sum(rec(test,v) for v in parts)


def run():
    counts=Counter()
    cells=list(catalog(counts))
    print("Cell enumeration",dict(counts),flush=True)
    check(len(cells)==len(TESTS)==319,"representative count")
    total=0
    stats=Counter()
    for i,(case,test) in enumerate(zip(cells,TESTS)):
        try:total+=check_test(case,test,stats)
        except ArithmeticError as exc:raise ArithmeticError(("cell",i,exc)) from exc
    print("Certificates",dict(stats),"terminal tests",total)
    print("No rank-one block at eleven contacts.")


if __name__=="__main__":
    run()


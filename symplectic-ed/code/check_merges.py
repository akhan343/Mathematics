"""Cross-check the merged formula over Q[t]/(t^(2 dim+2)), using joint charts.

Uses the paper's general chart routine and a forward recursion on grid edges.
Neither the residue modulus nor the integer recurrence of merges.py is used.
All power series have exact rational coefficients, with no analytic truncation.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod
import platform
import resource
import sys
from time import perf_counter

import flint
from flint import fmpq, fmpq_series as Series
import joint

WEIGHTS = (1,4,16,64)


def require(b):
    if not b:
        raise ArithmeticError("failed exact comparison")


@cache
def affine(u):
    return Series([1, u]).inv()


@cache
def tangent(u):
    return Series([fmpq(1, u), 1])


def factor(values):
    return prod(map(tangent, values), start=Series(1))


def node(p, n, a, z):
    return tuple(tuple(sorted(ls)) for ls in (p,n,a,z))


def parts(state):
    p,n,a,z=state
    return joint.positions(list(p),list(n),list(a),list(z))


def simplify(h, state):
    p,n,a,z=state
    if p and n or not z:
        return state, []
    _,u,v=parts(state)
    return node(p,n,a,[]),[i+j-h for i,j in u]+[i-j for i,j in v]


def tree(state, graph):
    if state in graph:
        return
    free, u, v = parts(state)
    transitions = []
    for pivot in free+u:
        h=sum(pivot)
        x,y=pivot
        active=() if y in state[-1] else ((x,) if x==y else pivot)
        nxt = joint.residual(*(list(s) for s in state),pivot)
        weights=[i+j-h for i,j in free+u if (i,j)!=pivot]+[i-j for i,j in v]
        f1,u1,v1=joint.positions(*nxt)
        for i,j in f1+u1:
            weights.remove(i+j-h)
        for i,j in v1:
            weights.remove(i-j)
        child,extra=simplify(h,node(*nxt))
        tree(child,graph)
        transitions.append((child,h,active,factor(weights+extra)))
    graph[state] = (t**(len(free)+len(u))*factor(i-j for i,j in v), transitions)


def families(m,r):
    w=WEIGHTS[:m]
    for sig in product([1,-1,0],repeat=m):
        if sig.count(0)!=m-r:
            continue
        coords = tuple(x*e for x,e in zip(w,sig) if e)
        c=[x for x in coords if x>0]
        d=[x for x in coords if x<0]
        unused=[x for x,e in zip(w,sig) if not e]
        if len(c)<len(d):
            p,n,z=c,d,unused
        else:
            p,n,z=d,c,[-x for x in unused]
        base=[x+y for x in c for y in d]
        base.extend(x-y for x in p for y in z)
        base.extend(x+y for x in n for y in z)
        root,extra=simplify(0,node(p,n,[],z))
        graph={}
        tree(root,graph)
        back=defaultdict(list)
        for v,(_,edges) in graph.items():
            for u,h,ids,coef in edges:
                back[u].append((v,h,ids,coef))
        yield coords,root,graph,back,factor(base+extra)


def entry(left,right):
    # Traverse the left chain backwards and the right chain forwards.
    X,A,G,back,c=left
    Y,B,H,_,d=right
    state=defaultdict(lambda:defaultdict(lambda:Series(0)))
    for a,(z,_) in G.items():
        if a!=A:
            state[a,B][None]=z
    ans=Series(0)
    def cross(a,y):
        radical=sum(a[:3],())
        return prod((t*(x+y) if x in radical else -1-t*(x+y) for x in X),start=Series(1))
    for a in G:
        for b in reversed(H):
            seen=state[a,b]
            if b!=B and a==A:
                ans+=sum(seen.values(),start=Series(0))*H[b][0]*prod(
                    (t*(x+y) for x in X for y in sum(b[:3],())), start=Series(1))
            def weighted(side,h):
                res = seen[None]
                for old,v in seen.items():
                    if old is None: continue
                    s,k=old
                    if s==side:
                        res+=v*fmpq(1, (k-h) if side==0 else (h-k))
                    else:
                        res+=v*t*affine(h+k)*(1 if side else -1)
                return res
            for u,h,_,coef in back[a]:
                val=weighted(0,h)*coef
                if u==A:
                    val*=fmpq(1,h)
                state[u,b][0,h]+=val
            for v,h,ids,coef in H[b][1]:
                val=weighted(1,h)*coef
                if b==B:
                    val*=fmpq(1,h)
                for y in ids:
                    val*=cross(a,y)
                state[a,v][1,h]+=val
    return ans*c*d*prod(affine(x+y) for x in X for y in Y)


def coefficient(m,r,expected):
    global t
    start=perf_counter()
    k=2*(r*(2*m-r)-r*(r-1)//2)+1
    flint.ctx.cap=k+2
    affine.cache_clear()
    tangent.cache_clear()
    t=Series([0,1])
    rows=list(families(m,r))
    a=Series(0)
    for x,y in product(rows,repeat=2):
        a+=entry(x,y)
    require(a.prec>=k+1)
    print('rank',m,r,'pairs',len(rows)**2,'exact scaled series',a,'elapsed',round(perf_counter()-start,3),flush=True)
    require(a.valuation()==k and a[k]==expected)
    return a[k]


if __name__=="__main__":
    print(platform.platform(),sys.version,'python-flint',flint.__version__)
    print('Exact rationals. Deterministic. No roots or sampling. Axes',WEIGHTS)
    for m,r,v in [(1,1,2),(2,1,4),(2,2,-4),(3,2,-44),(3,3,72)]:
        coefficient(m,r,v)
    u=coefficient(4,3,1056)
    v=coefficient(4,4,-3984)
    D=23184+4*u-v
    print('arithmetic output only',D,(D-2176)/2)
    print('peak RSS (Darwin bytes, Linux KiB)', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


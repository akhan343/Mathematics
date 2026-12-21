"""Merged path evaluation in Z / (base**(2*dimension+2)).
No floating point calculations or root enumeration. Indices are zero-based.
"""
from pathlib import Path
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
import sys
from time import monotonic
import platform
import resource

T = 2**32+1
W = (1, 4, 16, 64)
@cache
def inv(x):
    return pow(x, -1, mod)

@cache
def regular(x):
    return (T + inv(x)) % mod

def ordinary(xs):
    return prod(map(regular,xs)) % mod

def planes(m,r):
    for inds in combinations(range(m),r):
        for s in product([1,-1],repeat=r):
            w = tuple(f*W[i] for i,f in zip(inds,s))
            extra = tuple(W[i] for i in range(m) if i not in inds)
            yield chart(w, extra)

def chart(w,z):
    """DAG of pivot choices. Each state remembers the available labels
    and whether the one unused U column has served as a pivot."""
    pos = tuple(x for x in w if x>0)
    neg = tuple(x for x in w if x<0)
    common = [x+y for x in pos for y in neg]
    joint = bool(pos and neg and z)
    if joint:
        assert len(z)==1 and min(len(pos),len(neg))==1
        if len(neg)==1:
            (a,),b,c = neg,pos,-z[0]
        else:
            (a,),b,c = pos,neg,z[0]
        common += [a-c]+[x+c for x in b]
        u = a+c
    else:
        common += [x+y for x in w for h in z for y in (h,-h)]
    arcs = {}
    terminal = {}
    root = (w,False)
    def generate(node):
        if node in arcs: return
        arcs[node] = []
        v,full = node
        live = joint and not full and a in v and len(v)>1
        free = [(x,y) for x,y in combinations_with_replacement(v,2) if full or x*y>0]
        end = T**(len(free)+int(live))
        if live:
            end *= ordinary([y-c for y in v if y!=a])
            arcs[node].append(((v,True),u,(),1))
        terminal[node] = end % mod
        for i,j in free:
            h=i+j
            pivot=(i,) if i==j else (i,j)
            rem=tuple(x for x in v if x not in pivot)
            tang=[x+y-h for x,y in free if (x,y)!=(i,j) and
                  (x in pivot or y in pivot)]
            if live:
                if a not in rem or len(rem)==1:
                    tang.append(u-h)
                tang.extend(y-c for y in v if y!=a and (y in pivot or a in pivot))
            child = rem,full
            arcs[node].append((child,h,pivot,ordinary(tang)))
        for target,_,_,_ in arcs[node]: generate(target)
    generate(root)
    order = sorted(arcs,key=lambda n:(-len(n[0]),n[1]))
    back = {n:[] for n in order}
    for n in arcs:
        for j,h,p,k in arcs[n]:
            back[j].append((n,h,p,k))
    return w,ordinary(common),order,arcs,back,terminal

@cache
def cross(x,y):
    return T*inv(-1-T*(x+y)) % mod

@cache
def after(i,j):
    l,x=i
    r,y=j
    if l!=r: return (-1 if l else 1)*cross(x,y)
    return inv(x-y if l else y-x)

def evaluate(left,right):
    X,x0,A,down,_,stopL=left
    Y,y0,B,_,up,stopR=right
    base = x0*y0 % mod
    for x in X:
        for y in Y: base = base*inv(1+T*(x+y))%mod
    vals = defaultdict(dict)
    result = 0
    # Contributions at each grid vertex, split by the height of the last step.
    for l in A:
        for r in reversed(B):
            def factor(j):
                t=sum(k*after(i,j) for i,k in vals[l,r].items())
                if l==A[0] and r!=B[0]:
                    t+=stopR[r]
                return t%mod
            def mult(x):
                return prod(T*(x+y) if y in r[0] else -1-T*(x+y) for y in Y)
            for target,h,p,k in down[l]:
                v=factor((0,h))*k*prod(mult(x) for x in p)
                if l==A[0]: v*=inv(h)
                vals[target,r][0,h]=v%mod
            for target,h,p,k in up[r]:
                v=factor((1,h))*k
                if target==B[0]: v*=inv(h)
                vals[l,target][1,h]=v%mod
            if r==B[0] and l!=A[0]:
                result+=sum(vals[l,r].values())*stopL[l]*prod(mult(x) for x in l[0])
    return result*base%mod

def run(m,r):
    global mod
    start = monotonic()
    inv.cache_clear()
    regular.cache_clear()
    after.cache_clear()
    cross.cache_clear()
    degree = 2*(r*(2*m-r)-r*(r-1)//2)+1
    mod = T**26
    S = list(planes(m,r))
    answer=0
    table=[]
    for i,p in enumerate(S):
        row=0
        table.append([])
        for j,q in enumerate(S[:i+1]):
            val=evaluate(p,q)
            table[-1].append(val)
            row+=(1 if i==j else 2)*val
        answer=(answer+row)%mod

    v,s=divmod(answer % T**(degree+1),T**degree)
    assert not s,(v,s,answer)
    if v>T//2: v-=T
    print('m',m,'r',r,'planes',len(S),'coefficient',v, 'time',round(monotonic()-start,3),flush=True)
    return v,table

def source(r, table):
    """Print individual equalities to keep the working set of kernel reduction small."""
    s = ['module','public import SP03.MergeSum','',
         '/-! Rank %d. Reproduce with code/merges.py. Every grid is evaluated by the kernel. -/'%r,
         '@[expose] public section','namespace SP03.Merge','set_option maxRecDepth 30000',
         'set_option maxHeartbeats 8000000','']
    for i,row in enumerate(table):
        acc='(start (test %d %d))'%(r,i)
        for j,val in enumerate(row):
            label='g%d_%d_%d'%(r,i,j)
            s.append(f'theorem {label} : test {r} {i} {j} =\n    {val} := by decide +kernel')
            if i!=j:
                acc=f'(addTo {acc} {label})'
        c=2*sum(row[:-1])+row[-1]
        s.append(f'theorem sum{r}_{i} : column {r} {i} =\n    {c} :=\n  lastEntry {acc} {label}\n')
    acc=f'(start (column {r}))'
    for i in range(len(table)):
        acc=f'(addTo {acc} sum{r}_{i})'
    res=1056 if r==3 else T-3984
    s.extend([f'theorem check{r} : clean {r} ∧ digit {r} = {res} :=',
        f'  report (by decide +kernel) {acc} (by decide +kernel) (by decide +kernel)',
        '', 'end SP03.Merge', ''])
    return '\n'.join(s)

if __name__=='__main__':
    print(platform.platform(),sys.version,'radix',T,'weights',W,flush=True)
    print('Exact modular arithmetic, identical axes. No random sampling or numerical roots.')
    targets = {(1,1):2,(2,1):4,(2,2):-4,(3,2):-44,(3,3):72,(4,3):1056,(4,4):-3984}
    for (m,r),expected in targets.items():
        v,t = run(m,r)
        if v!=expected: raise ValueError((m,r,v))
        if m==4:
            path=Path(__file__).resolve().parents[1]/'lean'/'SP03'/('MergeThree.lean' if r==3 else 'MergeFour.lean')
            text=source(r,t)
            if sys.argv[1:]==['--generate']:
                path.write_text(text)
            if path.read_text()!=text: raise ValueError(path)
            print(path.name,'verified',sum(map(len,t)),'grid inputs and outputs')
    print('peak RSS (Darwin bytes, Linux KiB)',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


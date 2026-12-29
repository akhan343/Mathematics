"""Generate proof trees checked by TR31.Forest.

The only non-Boolean inputs to a tree are references to kernel-checked
binary independence theorems. All splits and all leaf matches are checked
again when the generated module is compiled.
"""
from pathlib import Path
from math import comb
import json
from route import children, sides
from shapes import canonical, twins, truncate, weight, blocks, dual, sizes


def opening(p,n,s,delta,tau=None,partition=None):
    q=n-p
    d=p*q+1
    r=s*(d-p)-comb(n-1,p)+delta
    if tau is None:tau=r//(d-n)
    h=r-tau*(d-n)
    if h<0 or h%4:raise ValueError((p,n,s,h))
    A,B,C=s-tau-h//2,tau,h//4
    if min(A,B,C)<0:raise ValueError((p,n,s,A,B,C))
    X,Y=twins(p,q) if C else ((),())
    L=truncate((p,q-1,A,B,0,0,((X,C),) if C else ()))
    R=truncate((q,p-1,B,A,0,0,((Y,C),) if C else ()))
    if partition is not None:
        # Two runs of equal masks can use different axes on the next split.
        (g,k),*rest=L[-1]
        if not 0<partition<k:raise ValueError((partition,k))
        L=(*L[:-1],((g,partition),(g,k-partition),*rest))
    if weight(L)+weight(R)<min(s*d,comb(n,p)):
        raise ValueError((p,n,s,delta))
    return A,B,C,L,R


def complement(S):
    a,b,t,s,c,f,gs=S
    return b,a,t,c,s,f,tuple((dual(a+b,g),k) for g,k in gs)


def key(S):
    a,b=S[:2]
    gs=[dual(a+b,g) if a>b else g for g,t in blocks(S) for _ in range(t)]
    return min(a,b),a+b,tuple(sorted(gs))


def arr(xs):
    return '['+','.join(map(str,xs))+']'


def node(S):
    a,b,t,s,c,f,H=S
    return f'⟨{a},{a+b},{t},{s},{c},{f},'+arr('('+arr(g)+','+str(k)+')' for g,k in H)+'⟩'


def emit_tree(S,tree,leaf,imports):
    if weight(S)>comb(S[0]+S[1],S[0]):raise ValueError(S[:6])
    if tree=='bc':
        layers=[(d,k) for d,k in sizes(S)+[(1,S[5])] if k]
        D=max((d for d,k in layers),default=0)
        M=comb(S[0]+S[1],S[0])
        for d,k in layers:
            w=sum(a*b for a,b in layers if a>=d)
            if w>d and w-d+(d-1)*D>=M:raise ValueError(('bc',S[:6]))
        return '.bc'
    if tree in ('num','direct'):
        K=key(S)
        group,mod=leaf(K)
        imports.add(mod)
        return f'(.num {K[0]} {K[1]} {group}.groups {group}.valid)'
    if tree[0]=='dual':
        return '(.dual '+emit_tree(complement(S),tree[1],leaf,imports)+')'
    if tree[0]=='pro':
        imports.add('TR31.NodePromoteCheck')
        return f'(.pro {tree[1]})'
    axes,params,x,y=tree
    U,V=children(S,sides(S,axes),*params)
    if weight(U)+weight(V)+S[5]!=weight(S):raise ValueError('lost weight')
    a=emit_tree(U,x,leaf,imports)
    b=emit_tree(V,y,leaf,imports)
    return '(.cut ⟨'+','.join(map(str,params))+','+arr(axes)+'⟩\n    '+a+' '+b+')'


def root_body(p,n,s,data,leaf,imports):
    delta,x,y,*tau=data
    A,B,C,L,R=opening(p,n,s,delta,*tau)
    local=set()
    left=emit_tree(L,x,leaf,local)
    right=emit_tree(R,y,leaf,local)
    imports.update(local)
    promo='TR31.NodePromoteCheck' in local
    extra='Node.promoteCheck' if promo else 'basic'
    args=f' (e : Extra {extra}) (pr : Prior {p} {n})' if promo else ''
    if '.num ' in left+right:
        imports.add('TR31.ForestFast')
        func,rule='fastRoot','fastProve'
    else:
        func,rule='root','prove'
    tag=f'r_{p}_{n}_{s}'
    proof='e (fun _ => pr)' if promo else 'plain (fun h => False.elim (h rfl))'
    code=f"""private theorem test_{tag} : {func} {extra} {p} {n} {s} {A} {B} {C}
    {node(L)} {node(R)}
    {left}
    {right} := by decide +kernel

theorem {tag} (rules : Rules){args} : Goal {p} {n} {s} :=
  {rule} rules {proof} test_{tag}

"""
    return code,promo


def emit_module(name,rows,leaf,ns='High'):
    imports={'TR31.Forest'}
    parts={}
    promos=[]
    for p,n,s,data in rows:
        text,pr=root_body(p,n,s,data,leaf,imports)
        parts[p,n,s]=text
        if pr:promos.append((p,n,s))
    content='module\n'+''.join(f'public import {i}\n' for i in sorted(imports))
    content+=f"""
/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.{ns}
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

"""+''.join(parts.values())+f'end TR31.Forest.{ns}\n'
    name=Path(name)
    name.parent.mkdir(parents=True,exist_ok=True)
    if not name.exists() or name.read_text()!=content:name.write_text(content)
    return promos


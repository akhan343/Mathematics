"""Exploratory search for rank-one angular certificates.

Use python3 -IB experiments/plucker2eleven_find.py with NumPy and SciPy
installed, optionally passing a representative number instead of the
default 158. Read the stored bisection tree for that cell, try to recover
simple products by sampled linear programs and reproduce the larger LP
on the angular basis at a leaf of cell 158. The exact verifier is separate.
Floating-point suggestions need not be unique and are never trusted.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,gcd,lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from plucker2eleven import catalog,vertices
from plucker2eleven_check import forms,TESTS,check_test
from plucker2cells import collect,cell_parts,powers
from plucker2proof import mul


def sampled_forms(vs,A):
    """Approximate signs and product inequalities at random barycenters."""
    n,D,bank=forms(A)
    points=np.vstack([np.random.dirichlet([z]*len(vs),size=850) for z in (.25,1,5)])
    t=points@np.array(vs,float)
    mat=np.c_[t,np.ones(len(t))]*np.pi/n
    def values(f):
        if not f:return np.zeros(len(t))
        return np.cos(mat@np.array(list(f)).T)@np.array(list(f.values()))
    W=np.column_stack([values(f) for f in bank])
    y=values(D)
    scale=np.max(abs(W),axis=1)
    mask=scale>0.005
    return W[mask]/scale[mask,None],y[mask]/scale[mask]**2


def proposals(vs,A):
    W,D=sampled_forms(vs,A)
    pos=[int(i) for i in np.where(W.min(axis=0)>=-1e-8)[0]]
    neg=[int(i) for i in np.where(W.max(axis=0)<=1e-8)[0]]
    for i in pos:
        for j in neg:
            yield ('sign',i,j)
    for g in (12,18):
        pairs=list(combinations(range(g),2))
        X=np.array([W[:,i]*W[:,j] for i,j in pairs]).T
        best=[]
        for (i,j),z in zip(pairs,X.T):
            neg=z<-1e-8
            if not neg.any():continue
            pos=z>1e-8
            lo=max(0,(D[neg]/z[neg]).max())
            hi=(D[pos]/z[pos]).min() if pos.any() else 10
            if lo>hi+1e-6 or hi<1e-6:continue
            for q in range(1,25):
                k=int(max(1,np.ceil(q*lo-1e-7)))
                if k/q<=hi+1e-7 and np.min(D-z*k/q)>-1e-8:
                    best.append((q,('p',(i,j,str(Q(k,q))))))
                    break
        for _,test in sorted(best)[:3]:yield test
        r=linprog(np.ones(len(pairs)),A_ub=X,b_ub=D+1e-9)
        if not r.success:continue
        v=np.maximum(0,r.x)
        for q in (2,3,4,5,6,8,10,12,16,24,50,100):
            c1=np.ceil(v*q-1e-8).astype(int)
            if np.min(D-X@(c1/q))>=-1e-8:
                yield ('p',)+tuple((i,j,str(Q(int(z),q))) for (i,j),z in zip(pairs,c1) if z)
                break


def matrix(A,v,p,lim=12,J=50):
    """Approximate Bernstein coordinates on a common harmonic basis."""
    n,D,W=forms(A)
    ids=list(combinations(range(lim),2))
    H=[D]+[collect(mul(W[x],W[y],n),n) for x,y in ids]
    den=lcm(*(x.denominator for u in v for x in u))
    N=den*n*8
    V=[tuple(int(x*den) for x in u)+(den,) for u in v]
    prim=V[p[0]]
    delta=[tuple(x-y for x,y in zip(V[a],prim)) for a in p[1:]]
    A={}
    for j,f in enumerate(H):
        for e,c in f.items():
            k=tuple(8*sum(s*x for s,x in zip(e,row)) for row in delta)
            r=sum(s*x for s,x in zip(e,prim))
            if k not in A:A[k]=np.zeros(len(H),complex)
            A[k][j]+=c*np.exp((1j*np.pi*8*r)/N)
    vec=np.vstack(list(A.values()))
    old=list(A)
    fac=[]
    for f in range(2):
        g=gcd(*(abs(x[0]) for x in old)) or N
        if g>=2*N:g=gcd(g,N)
        d=max(abs(x[0]) for x in old)//g
        mp={}
        row=[];col=[];values=[]
        for l,e in enumerate(old):
            for k,terms in powers(d,e[0]//g):
                step=k*(g//2)
                r=tuple(x-step for x in e[1:])
                x=mp.setdefault(r,len(mp))
                val=np.exp(1j*np.pi*step/N)
                for t,w in terms:
                    row.append(x*(2*d+1)+t);col.append(l);values.append(val*(w/comb(2*d,t)))
        R=coo_matrix((values,(row,col)),shape=(len(mp)*(2*d+1),len(old))).tocsr()
        fac.append((d,g))

        if f==0:
            vec=(R@vec).reshape(len(mp),2*d+1,-1)
            old=list(mp)
        else:
            ks=np.array(list(mp))[:,0]*np.pi/N
            col=1+0j*ks
            ts=np.zeros((J+1,len(mp)),complex)
            for y in range(J):
                for r in range(y,J+1):ts[r]+=col*comb(r,y)
                col*=0.5j*ks/(J-y)
            terminal=np.r_[ts,ts.conj()*np.exp(1j*ks)]
            out=[]
            for j in range(vec.shape[1]):
                a=(R@vec[:,j,:]).reshape(len(mp),2*d+1,-1)
                b=terminal@a.reshape(len(mp),-1)
                out.append(b.real.reshape(-1,len(H)))
            return ids,np.vstack(out),fac

def matrix_lp(ids,R):
    S=np.max(abs(R),1)
    mask=S>0.00001
    H=R[mask]/S[mask,None]
    y,X=H[:,0],H[:,1:]
    sel=set()
    def insert(C,k):
        sel.update(np.argsort(C)[:k])
    insert(y,120)
    for step in range(15):
        a=sorted(sel)
        p=linprog(np.r_[np.zeros(len(ids)),-1],A_ub=np.c_[X[a],np.ones(len(a))],b_ub=y[a],bounds=[(0,6)]*len(ids)+[(None,1)])
        if not p.success:return None,None
        v=p.x[:-1]; Y=y-X@v
        if Y.min()>=p.x[-1]-1e-7:
            break
        insert(Y,50)
    print('max slack',min(Y),flush=True)
    if min(Y)<-1e-6:return None,None
    for frac in [.25,.03,0]:
        target=max(0,min(Y))*frac
        for step in range(20):
            a=sorted(sel)
            p=linprog(np.ones(len(ids)),A_ub=X[a],b_ub=y[a]-target)
            if not p.success:break
            v=p.x
            Y=y-X@v
            if Y.min()>=target-1e-7:
                for q in (1,2,3,4,5,6,8,10,12,20,24,32,48,64,100,256,512,1024,4096):
                    for w in (np.round(v*q),np.ceil(v*q-1e-7)):
                        if min(y-X@(w/q))>=target*.5-1e-8:
                            return min(Y),[(a,b,Q(int(j),q)) for (a,b),j in zip(ids,w) if j]
                return min(Y),[(a,b,Q(float(j)).limit_denominator(100000)) for (a,b),j in zip(ids,v) if j>1e-8]
            insert(Y,40)
    return None,None

def leaves(test,vs):
    if test[0]!='split':
        yield test,vs
        return
    _,(i,j),left,right=test
    md=tuple((x+y)/2 for x,y in zip(vs[i],vs[j]))
    for d,sub in ((i,left),(j,right)):
        yield from leaves(sub,tuple(md if k==d else row for k,row in enumerate(vs)))


def run(idx):
    from collections import Counter
    case=next(row for i,row in enumerate(catalog()) if i==idx)
    b,d,h,A,vs,_=case
    np.random.seed(1419+idx)
    test=TESTS[idx]
    if test[0]=='auto':
        print('Direct identity or gap test',check_test(case,test,Counter()))
        return
    for k,v in enumerate(cell_parts(vs)):
        for tree,cell in leaves(test[k+1] if test[0]=='tree' else test,v):
            chosen=None
            if tree[0]=='order':
                ids,M,_=matrix(A,cell,tree[1])
                _,terms=matrix_lp(ids,M)
                if terms:
                    chosen=('order',tree[1],tuple((i,j,str(q)) for i,j,q in terms))
            elif tree[0]=='tangent':
                # Retain the archived null direction and compare small orders
                # of magnitude in the mass identity on this piece.
                for t in (8,16,32,4,64,2,128):
                    trial=('tangent',tree[1],t,*tree[3:])
                    try:check_test((b,d,h,A,cell,()),trial,Counter())
                    except ArithmeticError:continue
                    chosen=trial
                    break
            else:
                for trial in proposals(cell,A):
                    try:check_test((b,d,h,A,cell,()),trial,Counter())
                    except ArithmeticError:continue
                    chosen=trial
                    break
            if chosen:
                count=check_test((b,d,h,A,cell,()),chosen,Counter())
                print('Recovered',chosen,'terminal tests',count,flush=True)
            else:
                print('No new candidate. Stored witness',tree,flush=True)


if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 158)


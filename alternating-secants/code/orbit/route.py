"""Search for finite orbit splitting certificates."""
from shapes import *
from threshold import paths
import sys,time
from functools import cache

@lru_cache(128)
def preferred(a,b,g):
    if g==pair(a,b):return a-2
    if g==dual(a+b,pair(b,a)):return b-2
    # Minimize the largest part of the split.
    freq=[0]*(a+b)
    for x in g:
        for j in bits(x):freq[j.bit_length()-1]+=1
    return min(range(a+b),key=lambda j:abs(2*freq[j]-len(g)))

def sides(S,L):
    a,b,A,B,C,P,H=S
    G=[[],[]]
    for (g,t),j in zip(H,L):
        for seq,y in zip(G,divide(g,j)):
            if y:seq.append((y,t))
    return canonical(a,b-1,0,0,0,0,G[0]),canonical(a-1,b,0,0,0,0,G[1])

def children(S,base,i,j,l,x,y):
    a,b,A,B,C,P,H=S
    l0,l1=base
    def build(R,I,J,K,X,h,z):
        a,b,r,s,t,u,G=R
        return a,b,r+I,s+J,t+K,u+X,(G+((h,z),) if z else G)
    return (build(l0,A-i,B-j+i,C-l-2*y,l+x,dual(a+b-1,pair(b-1,a)),y),
            build(l1,i,j-2*x,C*0+l+A-i,B-j+y,pair(a-1,b),x))

def numbers(S,base,wide=0):
    a,b,A,B,C,P,H=S
    M=comb(a+b,a)
    slack=M-weight(S)+P
    assert slack>=0
    W=A*(a*b+1-a)+B*b+C*(a+1)+weight(base[0])-comb(a+b-1,a)
    L=(a-1)*(b-1)
    if min(a,b)<2:return
    def ks(n,den):
        if n<=2:return list(range(n+1))
        return list(dict.fromkeys([n//2,0,n,n//5,4*n//5,n*den//(a+b),9*n//10,n//3,2*n//3] + ([n*z//20 for z in range(21)] if wide else [])))
    ratios=(1,0,2,3) if not wide else tuple(range(4))
    shifts=[0,1,2] if slack>0 else [0]
    tried=set()
    for J in ks(B,a):
      for Z in ks(C,a):
       for rr in ratios:
        tx=J*rr//6
        ty=(C-Z)*rr//6
        for e in shifts:
         want=slack*(b if e==0 else (0 if e==1 else a+b))//(a+b)
         v=W+want+tx-ty-b*J-a*Z
         i=min(A,max(0,(v+L//2)//L))
         residual=v-L*i
         for j,l in [(J,Z),(min(B,max(0,J+(residual+b//2)//b)),Z),(J,min(C,max(0,Z+(residual+a//2)//a)))]:
          w=i*L+b*j+a*l-W
          capx,capy=j//2,(C-l)//2
          if w<-capy or w-slack>capx:continue
          t=min(capx,max(-capy,w-want))
          x=max(0,t);y=max(0,-t)
          if rr and capx>x and capy>y:
            h=min(capx-x,capy-y)
            x+=h;y+=h
          for X,Y in [(x,y),(min(capx,max(0,w)),0),(0,min(capy,max(0,slack-w)))]:
            proposal=i,j,l,X,Y
            if 0<=w-X+Y<=slack and proposal not in tried:
                tried.add(proposal)
                yield proposal

def find(S,wide=False,mode=0):
    a,b,A,B,C,P,H=S
    L=tuple((a+b-1 if a<b else 0) if mode==1 else preferred(a,b,g) for g,t in H)
    M1=comb(a+b-1,a)
    M2=comb(a+b-1,b)
    base=sides(S,L)
    best=None;choice=None
    for u in numbers(S,base,wide):
        h0,h1=children(S,base,*u)
        gap=deficiency(h0),deficiency(h1)
        if not any(gap):
            return L,u,h0,h1
        key=(sum(c for c,g in zip((M1,M2),gap) if g),sum(gap))
        if best is None or key<best:
            best=key
            choice=L,u,h0,h1
    return choice

def solve(S,limit=1500):
    if not deficiency(S):return 'bc'
    a,b=S[:2]
    M=comb(a+b,a)
    if M<=limit or (min(a,b)==3 and M<=3000) or min(a,b)<2:
        return 'num'
    row=find(S)
    if not row:row=find(S,True)
    if not row:row=find(S,True,1)
    if not row:return 'direct'
    L,u,V,W=row
    assert weight(V)+weight(W)==weight(S)-S[5]
    assert weight(V)<=comb(a+b-1,a) and weight(W)<=comb(a+b-1,b)
    return [L,u,solve(V,limit),solve(W,limit)]

def route(p,n,s,limit=1500):
    rho=comb(n,p)-s*(p*(n-p)+1)
    d=p*(n-p)+1
    l=d-n
    r=s*(d-p)-comb(n-1,p)
    delta=min(range(min(0,rho),max(0,rho)+1),key=lambda z:(((r+z)%l)%4,(r+z)%l,z))
    S,T=initial(p,n,s,delta)
    assert weight(S)+weight(T)==min(comb(n,p),s*d)
    return delta,solve(S,limit),solve(T,limit)

def stats(S,tree,cnt):
    if isinstance(tree,str):
        cnt[tree]+=1
        if tree!='bc':
            m=comb(sum(S[:2]),S[0])
            cnt['sum']+=m**3
            cnt['mx']=max(cnt['mx'],m)
            if tree=='fail':
                if cnt['fail']<3:print('FAIL',S[:6],[(len(g),t) for g,t in S[6]],m,flush=True)
        return
    L,u,R,Q=tree
    T,V=children(S,sides(S,L),*u)
    stats(T,R,cnt)
    stats(V,Q,cnt)

if __name__=='__main__':
    for rk in sys.argv[1:]:
        p,n=map(int,rk.split(','))
        m=comb(n,p);d=p*(n-p)+1
        for s in sorted({m//d,(m+d-1)//d}):
            start=time.monotonic()
            D,U,V=route(p,n,s)
            S,T=initial(p,n,s,D)
            c=Counter()
            stats(S,U,c)
            stats(T,V,c)
            print(p,n,s,c,round(time.monotonic()-start,3),flush=True)


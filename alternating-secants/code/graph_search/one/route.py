from tracecycle3 import *
from dtest import *
from functools import cache
import itertools as it
from collections import Counter,defaultdict

def sgn(x):return (x>0)-(x<0)
def add(X,Y):return tuple(x+y for x,y in zip(X,Y))
def sub(X,Y):return tuple(x-y for x,y in zip(X,Y))
def mul(X,t):return tuple(x*t for x in X)

def weight(k,r,x):
 z,a,d,e=x
 return 3*k*a+r*(3*d+2*e)

@cache
def act(k,r,f,u):
 W=(27*k,6*k*r-27*f-18*u,(3*k-8)*k,12*k)
 if min(W)<0: return None
 P=period(k,r,f,u,7)
 if not P:return None
 return W,P

@cache
def checkC(k,r,f,u,b,c,q):
 z,a,d,e=q
 return ok(k,r,0,z,f,u,a,b,c,d,e,0,0)
def order(k,r,z):
 return k*r*(2*z+k+r-2)//2
@cache
def OKB(k,m,x,y,w):
 if min(x,y,w)<0:return False
 return ok(k,0,0,m,x,y,w//3,w%3,0,0,0,0,0)
def sizeB(k,m):
 return comb(k+m,3)-comb(m,3)

def target(k,m,side):
 t=(m-1)//9
 assert 9*t+1==m
 return X(k,t,side),C(t),3*A(t)
def slack(k,m,Q):
 x,y,w=Q
 return sizeB(k,m)-D(m+k)*x-(2*(m+k)+k-6)*y-k*w
@cache
def qs(k,m):
 return [q for q in states(k,m) if min(q)>=0]
@cache
def options(k,r,f,u):
 packets=packs(k,r,f,u,7)
 W=act(k,r,f,u)[0]
 def score(t):
  return sum(abs(i*W[0]-j*t[0]) for i,j in zip(t,W))/t[0]
 return sorted(packets,key=score)
def cells(k,r,m,Q,R):
 z=m-r
 f,u,w=sub(Q,R)
 b=max(0,Q[2]%3-R[2]%3)
 c=max(0,R[2]%3-Q[2]%3)
 a=Q[2]//3-R[2]//3-c
 d,e,_=R
 g=slack(k,m,Q)
 assert order(k,r,z)-D(m+k)*f-(2*(m+k)+k-6)*u-k*(3*a+b+2*c)-r*(3*d+2*e)==g
 return f,u,b,c,g,(z,a,d,e)

def cap(H):
 return sum(abs(min(0,i)) for i in H)
@cache
def reach(k,r,f,u,b,c,q,L=5):
 z,a,d,e=q
 if min(q)<0:return
 W,P=act(k,r,f,u)
 if z>W[0] and min(sub(q,W))>=0:
  out=reach(k,r,f,u,b,c,sub(q,W),L)
  if out:return out[0],out[1]+tuple(P)
 if z>12:
  for t in sorted(options(k,r,f,u),key=lambda t:sum(abs(i*z-j*t[0]) for i,j in zip(t,q))/t[0]):
   if min(sub(q,t))<0:continue
   out=reach(k,r,f,u,b,c,sub(q,t),L)
   if out:
    return out[0],out[1]+(t,)
   if z>35:break
 else:
  if z<=2 and checkC(k,r,f,u,b,c,q):return q,()
  for t in options(k,r,f,u):
   new=sub(q,t)
   if min(new)<0:continue
   out=reach(k,r,f,u,b,c,new,L)
   if out:
    return out[0],out[1]+(t,)
  if z<=L and checkC(k,r,f,u,b,c,q):return q,()
def cproof(k,r,m,Q,R,lim=6):
 f,u,b,c,g,q=cells(k,r,m,Q,R)
 h=abs(g)//(3*k)
 assert min(q)>=0
 assert min(f,u,b,c)>=0
 if not act(k,r,f,u):return
 for j in range(h,max(-1,h-5),-1):
  corr=j*sgn(g)
  q1=add(q,(0,corr,0,0))
  if min(q1)<0:continue
  out=reach(k,r,f,u,b,c,q1,lim)
  if out:
   q0,P=out
   return (k,r,f,u,b,c,q0),P,corr

@cache
def pred(k,m,Q,rmax=7):
 opts=[]
 for r in range(3,min(rmax,m-3)+1):
  for R in qs(k,m-r):
   if not nextok(k,r,R,Q):continue
   f,u,w=sub(Q,R)
   if not act(k,r,f,u):continue
   penalty=abs(Q[2]%3-R[2]%3)
   score=15*r+10*penalty+4*abs(3*f+2*u-k*r//3)+5*abs(u-r//9)
   opts.append((score,m-r,R))
 return sorted(opts)
def solve(k,m0=27,M=600,hmax=7,lim=5):
 N=81*k
 best={}
 pool=set()
 edges={}
 possible={}
 counters=Counter()
 def choose(m,Q,endpoint):
  res=pred(k,m,Q,hmax)
  if m<m0 and sizeB(k,m)<=M and OKB(k,m,*Q):return (None,(k,m,*Q))
  for _,i,R in res:
   if (i,R) not in best:continue
   proof=cproof(k,m-i,m,Q,R,lim)
   if not proof:continue
   return (i,R),proof
  if m<m0 and sizeB(k,m)<=1.5*M and OKB(k,m,*Q):return (None,(k,m,*Q))
 for m in range(3,N+m0+9):
  for Q in qs(k,m):
   c=choose(m,Q,False)
   if c:best[m,Q]=c
  if m>=5 and (m-5)%9==0 and m+k>=10:
   for e in (0,1):
    Q=target(k,m,e)
    g=slack(k,m,Q)
    assert (2*e-1)*g<=0
    c=choose(m,Q,True)
    if c:edges[m,e]=c
    else:counters[(m,e)]+=1
  if m>m0 and not any(i>=m-10 for i,q in best):
   print('Dead at',m,flush=True);break
 print('k',k,'states',len(best),'ends',len(edges),'fail',len(counters),list(counters)[:16],'cached',reach.cache_info(),flush=True)
 used=set();C0=set();D0=set();B0=set()
 for j,c in edges.items():
  while True:
   i,x=c
   if i is None:
    B0.add(x);break
   y,path,_=x
   C0.add(y)
   D0.update((y[:4],t) for t in path)
   if i in used:break
   used.add(i);c=best[i]
 costs=[sizeB(k,m) for k,m,*_ in B0]+[order(k,r,q[0]) for k,r,f,u,b,c,q in C0]+[k*r*t[0] for (k,r,f,u),t in D0]
 print('   used',len(used),'B',len(B0),'C',len(C0),'D',len(D0),'max',max(costs,default=0),'sum²',sum(i*i for i in costs),'sum³',sum(i**3 for i in costs),'test count',len(costs),flush=True)
 return best,edges,counters
if __name__=='__main__':
 for s in sys.argv[1:]:
  solve(int(s))


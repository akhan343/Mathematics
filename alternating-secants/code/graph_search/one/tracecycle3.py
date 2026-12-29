from cubmix import *
from functools import lru_cache
from time import time
def l(k,m):
 n=m+k
 return int(P(n)-(P(m)-F(4*(m-2),27)-F(20,81))-F(4*(m-1),9))
def states(k,m):
 y0=(4*(m-1))//9
 n=m+k
 R=comb(n,3)-comb(m,3)
 x0=l(k,m)
 for s in range(3,-5,-1):
  y=y0+s
  for r in range(-k,k+1):
   x=x0+r
   W,d=divmod(R-D(n)*x-(E(n)+k)*y,k)
   if d:continue
   h=3*r+2*s
   if abs(h)>k+3:continue
   yield x,y,W
def nextok(k,r,a,b):
 x,y,w=a;u,v,s=b
 return (u>=x and v>=y and 3*(u-x)+2*(v-y)<=2*k*r//3 and s//3-w//3>=max(0,w%3-s%3))
def offset(k,m,q):
 x,y,W=q
 return x-l(k,m),y-(4*(m-1))//9
def cycle(k,r,mo=5,period=None):
 N=period or 27*k
 if N%r:return
 start=mo+N*5
 ss={}
 for i in range(0,N+1,r):
  m=start+i
  opts=[]
  for x,y,w in states(k,m):
   if (m+r-5)%9==0:
    t=(m+r-5)//9
    target=X(k,t,0),C(t),3*A(t)
    if not nextok(k,r,(x,y,w),target):continue
   u,v=offset(k,m,(x,y,w))
   if v>1:continue
   opts.append((x,y,w))
  if not opts:return
  if not i:
   for q in opts:ss[offset(k,m,q),q]=(0,[q])
   continue
  cur={}
  for (first,p),(w,path) in ss.items():
   for q in opts:
    if not nextok(k,r,p,q):continue
    if i==N and first!=offset(k,m,q):continue
    u,v=offset(k,m,q)
    score=max(w,abs(3*u+2*v-1)+abs(v))
    if (first,q) not in cur or score<cur[first,q][0]:
     cur[first,q]=(score,path+[q])
  if not cur:return
  ss=cur
 return min(ss.values())
if __name__=='__main__':
 for k in range(2,11):
  for r in (3,): 
   out=cycle(k,r)
   print(k,r,out[0] if out else None,flush=True)

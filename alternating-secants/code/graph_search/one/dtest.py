from pathlib import Path
from functools import cache,lru_cache
from subprocess import Popen,PIPE
from math import gcd
import sys
p=Popen([str(Path(__file__).resolve().parents[3]/'build'/'p3m')],stdin=PIPE,stdout=PIPE,text=True)
@cache
def ok(k,r,h,z,F,U,a,b,c,d,e,v,w):
 p.stdin.write(' '.join(map(str,(k,r,h,z,F,U,a,b,c,d,e,v,w)))+'\n')
 p.stdin.flush()
 return int(p.stdout.readline())==0
@cache
def packs(k,r,f,u,H):
 L=k*r-3*f-2*u
 out=[]
 for h in range(2,H+1):
  for a in range(L*h//(3*k)+1):
   q,s=divmod(L*h-3*k*a,r)
   if s:continue
   for e in range(q//2+1):
    d,y=divmod(q-2*e,3)
    if y:continue
    if ok(k,r,h,0,0,0,a,0,0,d,e,f,u):out.append((h,a,d,e))
 return out
@cache
def period(k,r,f,u,H):
 W=(27*k,6*k*r-27*f-18*u,(3*k-8)*k,12*k)
 if min(W)<0:return
 P=packs(k,r,f,u,H)
 if not P:return
 if any(W[i]>0 and min(t[i]/t[0] for t in P)>W[i]/W[0] for i in range(1,4)):return
 if any(max(t[i]/t[0] for t in P)<W[i]/W[0] for i in range(1,4)):return
 @cache
 def split(z,a,d,e,j):
  if z==0:return () if a==d==e==0 else None
  for i in range(j,len(P)):
   h,A,D,E=P[i]
   if h<=z and A<=a and D<=d and E<=e:
    rem=split(z-h,a-A,d-D,e-E,i)
    if rem is not None:return (P[i],)+rem
  return None
 return split(*W,0)
if __name__=='__main__':
 for k in range(2,11):
  for r in range(3,6):
   W=[]
   for f in range(max(0,int(r*(3*k-2)/27)-2),int(r*(3*k-2)/27)+3):
    for u in range(0,3):
     for h in range(4,8):
      if period(k,r,f,u,h):
       W.append((f,u,h));break
   print(k,r,W,flush=True)

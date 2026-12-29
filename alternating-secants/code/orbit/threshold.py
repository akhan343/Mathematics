from math import comb
from collections import Counter
cut={6:1030,7:217,8:103,9:68,10:53,11:45,12:40,13:38,14:36,15:35,16:34}
def roots(p,n,s,delta=0):
 q=n-p;d=p*q+1; M=comb(n,p)
 cap=comb(n-1,p)
 t,h=divmod(s*(d-p)-cap+delta,(p-1)*(q-1))
 yield p,q-1,s-t-3*h,t,h,3*(d-2*p)-1,3*p,delta
 yield q,p-1,t,s-t-3*h,h,0,3*p+1,M-s*d-delta
def bc(M,items):
 w=D=0;gap=0
 for d,c in sorted(items,reverse=True):
  if not c or not d:continue
  assert c>0
  D=max(D,d)
  w+=c*d
  gap=max(gap,w-d+(d-1)*D+1-M)
 return gap
def score(a,b,A,B,h,u,v,sig):
 n=a+b
 M=comb(n-1,a)
 R=comb(n-1,a-1)
 L=(a-1)*(b-1)
 w=A*(a*b+1-a)+B*b+h*u-M
 best=(10**22,)
 if min(A,B)<0:return best
 for z in [0,sig//2,sig]:
  for adjust in [1,2,3,4,5,6,7,8,9,None]:
   j0=(B*adjust)//10 if adjust else B*a//(a+b)
   for shift in (0,1,2):
    i=(w+z-j0*b+((j0//3 if adjust else (B-j0)//2))+L//2)//L
    j=(w+z-i*L+(j0//3 if adjust else (B-j0)//2)+b//2)//b+shift-1
    t=i*L+b*j-w-z
    if not(0<=i<=A and 0<=j<=B and 0<=2*t<=j):continue
    gap1=bc(M,[(a*b+1-a,A-i),(b,B-j+i),(u,h)])
    gap2=bc(R,[(a*b+1-b,i),(a,A-i),(b+1,j-2*t),(2*b+1,t),(v,h)])
    test=(gap1+gap2,gap1,gap2,i,j,t,z)
    best=min(best,test)
    if not best[0]:return best
 return best
def paths():
 for p,limit in cut.items():
  for n in range(max(2*p,19 if p==6 else 18),limit):
   m=comb(n,p);d=p*(n-p)+1
   for s in sorted({m//d,(m+d-1)//d}):yield p,n,s
if __name__=='__main__':
 bad=Counter()
 mx=Counter();bc_all=[]
 for p,n,s in paths():
  rr=list(roots(p,n,s))
  gaps=[score(*r) for r in rr]
  bad[p]+=any(g[0] for g in gaps)
  if any(g[0] for g in gaps):
   mx[p]=max(mx[p],n)
   bc_all.append((p,n,s,*gaps))
 print(bad,mx,len(bc_all))
 for p in range(6,17):print([r for r in bc_all if r[0]==p][-1:])


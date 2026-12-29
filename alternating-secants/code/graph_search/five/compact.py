from pathlib import Path
from collections import Counter
from math import comb
import sys,json
def summarize(k):
 data=json.load(open(f'scheme{k}.json'))
 alljobs=set()
 def jobs(pre,J,link):
  _,c,L,G=link
  return set(map(tuple,[c,*L,*G]+([J] if J else [])))
 alljobs=sorted(set().union(*(jobs(*rule) for _,rule in data)))
 lookup={tuple(c):j for j,c in enumerate(alljobs)}
 refs={(m,*Q,side):i for i,((m,Q,side),rule) in enumerate(data)}
 def line(m,Q,side,t):
  x,y,w=Q
  n=m+81*k*t
  if side:
   s=(9*(n+k)**2-3*(n+k)+10)//162+side-1
   v=(n-5)//9
   y=v+1
   w=3*(1+9*comb(v+1,2))
   x=s-y-w//3
  else:
   x+=3*k*(3*k-2)*t
   y+=9*k*t
   w,r=divmod(comb(k+n,3)-comb(n,3)-(3*(k+n)-8)*x-(2*(k+n)+k-6)*y,k)
   assert not r
  T,S=divmod(w,3)
  u=min(comb(k+n,3)-comb(n,3),(3*(k+n)-8)*x+(2*(k+n)+k-6)*y+k*w)
  assert side==0 or ((u==comb(k+n,3)-comb(n,3)) if side==2 else (u==(3*(k+n)-8)*x+(2*(k+n)+k-6)*y+k*w))
  return n,x,y,T,S,u
 def encode(row):
  (m,Q,i),((p,R),J,(r,C,L,G))=row
  A=line(m,Q,i,0)
  B=line(m,Q,i,1)
  assert tuple(sub for sub in (A[1],A[2],3*A[3]+A[4]))==tuple(Q)
  assert B[4]==A[4] and B[1]==A[1]+3*k*(3*k-2) and B[2]==A[2]+9*k
  assert B[3]>=A[3] and B[5]>=A[5]
  def pk(s):
   packets=Counter(lookup[tuple(j)] for j in s)
   return sorted(packets.items())
  assert r+p==m+(81*k if J else 0)
  for t in (0,1,2,3):
   n,x,y,T,S,u=line(m,Q,i,t+(1 if J else 0))
   nn,xx,yy,TT,SS,uu=line(p,R,0,t)
   _,_,_,z,f,g,a,b,c,d,e,_,_=C
   assert x==xx+f and y==yy+g and S+c==SS+b
   norm=min((3*(z+r+k)-8)*f+(2*(z+r+k)+k-6)*g+k*(3*a+b+2*c)+r*(3*d+2*e),k*r*(k+r+2*z-2)//2)
   for _,_,h,_,_,_,l,_,_,j,jj,v,w in L+G*t:
    assert v==f and w==g
    assert 3*k*l+r*(3*j+2*jj)+h*(3*f+2*g)==k*r*h
    a+=l;d+=j;e+=jj;z+=h;norm+=k*r*h
   assert z==nn and d==xx and e==yy
   assert u+3*k*max(0,a+c+TT-T)<=uu+norm
   assert T>=TT+c
  return [list(A)+[B[3]-A[3],B[5]-A[5]],refs[(p,*R,0)],lookup[tuple(J)] if J else -1,lookup[tuple(C)],pk(L),pk(G),i]
 rows=[encode(row) for row in data]
 print(k,len(rows),len(alljobs),sum(len(v[4])+len(v[5]) for v in rows))
 Path(f'jobs{k}.txt').write_text(''.join(' '.join(map(str,j))+'\n' for j in alljobs))
 Path(f'data{k}.json').write_text(json.dumps(rows,separators=(',',':')))
for k in sys.argv[1:]:summarize(int(k))

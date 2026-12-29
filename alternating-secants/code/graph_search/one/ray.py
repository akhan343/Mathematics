from route import *
from collections import Counter
import json, os
from math import comb

def ray(k,m,Q,t):
 N=81*k; x,y,w=Q
 xx=x+t*3*k*(3*k-8)
 yy=y+t*36*k
 R=sizeB(k,m+N*t)
 ww,s=divmod(R-D(m+N*t+k)*xx-(2*(m+N*t+k)+k-6)*yy,k)
 assert not s and ww%3==w%3
 return xx,yy,ww

def jobB(k,m,Q):
 x,y,w=Q
 return k,0,0,m,x,y,w//3,w%3,0,0,0,0,0

def jobC(k,r,f,u,b,c,q):
 z,a,d,e=q
 return k,r,0,z,f,u,a,b,c,d,e,0,0

def jobD(k,r,f,u,t):
 h,a,d,e=t
 return k,r,h,0,0,0,a,0,0,d,e,f,u

def price(j):
 k,r,h,z=j[:4]
 return k*r*h if h else order(k,r,z) if r else sizeB(k,z)

def collect(choice):
 out=set()
 pre,J,link=choice
 if J:out.add(J)
 if link:
  r,C0,L,G=link
  out.add(C0)
  out.update(L)
  out.update(G)
 return out

def period_solve(k,m0=4,cap=7,L=5,save=True,rounds=3):
 N=81*k
 graph={}
 state=set()
 for m in range(m0,m0+N):
  for Q in qs(k,m):
   if min(Q)<0 or Q[1]>(4*(m-1))//9+2:continue
   state.add((m,Q))
 qlist=sorted(state)
 def opts(m,Q,end=False):
  init=None
  if sizeB(k,m)<=1250 and OKB(k,m,*Q):
   init=jobB(k,m,Q)
  if end and m==5 and k==4: raise AssertionError
  for r in range(3,cap+1):
   if r>k+3:continue
   wrap=m-r<m0
   if wrap and not init:continue
   mt=m+N*wrap
   if not wrap:Qt=Q
   elif end:Qt=target(k,mt,end-1)
   else:Qt=ray(k,m,Q,1)
   for R in qs(k,mt-r):
    pre=mt-r,R
    if pre not in state or not nextok(k,r,R,Qt):continue
    f,u,w=sub(Qt,R)
    if not act(k,r,f,u):continue
    yield pre,init if wrap else None,(mt,r,Qt,R)

 def proof(key):
  pre,J,(m,r,Q,R)=key
  c=cproof(k,r,m,Q,R,L)
  if c is None:return
  signature,atoms,corr=c
  f,u=signature[2:4]
  growth=act(k,r,f,u)[1]
  ht=lambda P: tuple(jobD(k,r,f,u,p) for p in P)
  return pre,J,(r,jobC(*signature),ht(atoms),ht(growth)*3)
 @cache
 def scores(key):
  pre,J,(m,r,Q,R)=key
  f,u,w=sub(Q,R)
  nn=m-r
  penalty=abs(Q[2]%3-R[2]%3)
  return 9*r+3*penalty+2*abs(3*f+2*u-k*r//3)+2*abs(u-r//9)
 entries=[]
 for m in range(1 if k>=9 else 10,(1 if k>=9 else 10)+N,9):
  for i in (0,1):
   Q=target(k,m,i)
   entries.append((m,Q,i+1))
 for m,Q in qlist: graph[m,Q,0]=sorted(opts(m,Q),key=scores)
 for m,Q,i in entries:graph[m,Q,i]=sorted(opts(m,Q,i),key=scores)
 print('raw',k,len(graph),sum(map(len,graph.values())),flush=True)
 done={}
 def shrink():
  while True:
   rm=[]
   for m,Q in state:
    key=m,Q,0
    links=graph[key]
    while links and links[0][0] not in state:links.pop(0)
    if not links:rm.append((m,Q))
   if not rm:break
   for node in rm:state.remove(node)
 def assess(key):
  found=[]
  for arc in graph[key]:
   if arc[0] not in state:continue
   if arc not in done:done[arc]=proof(arc)
   if done[arc]:found.append(arc)
   if len(found)==rounds:break
  return found
 while True:
  shrink()
  route={}
  failed=None
  stack=entries[:]
  while stack:
   source=stack.pop()
   if source in route:continue
   candidates=assess(source)
   if not candidates:
    failed=source
    break
   arc=candidates[0]
   route[source]=done[arc]
   stack.append((*arc[0],0))
  if not failed:break
  if failed[2]:
   print('FAIL',failed,'states',len(state),'done',len(done),flush=True);return
  state.remove(failed[:2])
 print('reachable',k,len(state),len(route),len(done),flush=True)
 def report(route):
  bundle=set().union(*(collect(c) for c in route.values()))
  jobs=Counter(1+(r!=0)+(h!=0) for k,r,h,*_ in bundle)
  cost=sum((price(j)+60)**2 for j in bundle)
  return cost,len(route),len(bundle),dict(jobs),max(map(price,bundle))
 print('first',k,report(route),flush=True)
 best=route; cost=report(route)[0]
 for passno in range(4):
  active=set().union(*(collect(c) for c in best.values()))
  new={}
  stack=entries[:]
  covered=set()
  while stack:
   key=stack.pop()
   if key in new:continue
   candidates=assess(key)
   if not candidates:break
   def score(arc):
    return (sum((price(j)+60)**2*(0.005 if j in covered else 0.35 if j in active else 1)
                for j in collect(done[arc])) + 12000*((*arc[0],0) not in new)
            +scores(arc))
   chosen=min(candidates,key=score)
   new[key]=done[chosen]
   covered.update(collect(done[chosen]))
   stack.append((*chosen[0],0))
  else:
   if report(new)[0]<cost:
    best=new;cost=report(new)[0]
    print('improved',k,report(new),flush=True)
 if save:
  with open('scheme'+str(k)+'.json','w') as file:json.dump(sorted(best.items()),file,separators=(',',':'))
 return best

if __name__=='__main__':
 for v in sys.argv[1:]:
  period_solve(int(v))


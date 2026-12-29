"""Search for proof trees in degree four from N=27 to N=234.

The first three hyperplane cuts can break up a pair of tangent balls
into a tangent and smaller pieces. Long runs are accelerated using the
arithmetic rule in FourBlockCheck. All terminal choices need independent
proofs. The small-case search handles the cases with no greedy path.
"""
from middle5 import *
from shapes import pair,twins,canonical
import time

def rstop(b,y,w,x,z,t,h):
 d=3*b+1; M=comb(b+3,3)
 if z<9*b and x:return 0
 if h and z+4*x<21*b:return 0
 if (y+w+t)*d<=M:return 1
 if t and z+4*x+h*8+w*(b+1)<6*b*b:return 0
 if w and z+4*x+h*8<3*b*b:return 0
 if y and y*d+9*b*b>M:return 0
 return 2
def step(b,A,B,h,K,mode=0):
 M=comb(b+3,3)
 R=M-4*A-B-8*h
 L=3*(b-1)
 goal=9*b
 cap=min(B-goal,2*R//(2*b-1))
 # exact rhs, choose efficiently
 opts=[]
 if cap<0:return
 start=max(0,(R-b*cap+L-1)//L)
 for y in range(start,min(A,R//L,start+20)+1):
    rem=R-L*y
    j=min(cap,2*rem//(2*b-1)); t=b*j-rem
    if not (0<=2*t<=j):continue
    x=A-y;w=j-2*t;z=B-j
    if rstop(b,y,w,x,z,t,h):
       opts.append((t if mode==0 else j,y,j,t))
 if not opts:return
 _,y,j,t=max(opts)
 return y,j,t
def opts(N,s):
 d=4*N-15;M=comb(N,4);L=d-N;r=s*(d-4)-comb(N-1,4)
 lo,hi=sorted((0,M-s*d))
 for delta in sorted({lo,hi,0,*range(max(lo,-6),min(hi,6)+1),-r%L,-r%L-L},key=lambda z:((z+r)%L,abs(z))):
    if lo<=delta<=hi:
        t,h=divmod(r+delta,L)
        for j in range(4):
            if (h+L*j)%4==0:
               yield (h+L*j)//4,t-j,delta
               break
def arms3(S):
 a,b,t,s,c,f,H=S
 n=a+b
 L=[]
 for g,k in H:
    if len(g)<=13 or g==pair(a,b): L.append(n-1)
    elif set(g).issubset(tangent(a,b)):L.append(n-1)
    elif set(dual(n,g)).issubset(tangent(b,a)):L.append(0)
    else:L.append(3)
 yield tuple(L)
 if H:yield tuple(n-1 for g,k in H)
 if H:yield tuple(0 for g,k in H)

def base3(S,depth=5):
 if r:=stop(S):return r
 a,b,t,s,c,f,H=S
 if depth==0 or b<4 or c==0:return
 for L in dict.fromkeys(arms3(S)):
    R,D,K=intervals(S,L)
    if R<0:continue
    l=min(c,R//3)
    for off in range(25):
        if off>l:break
        z=R-3*(l-off)
        yl=max(0,z-K); yu=min((c-l+off)//2,z)
        if yl>yu:continue
        end=False
        for y in dict.fromkeys((yl,yu)):
            u=[0,0,l-off,0,y]
            X,Y=cut(S,u,L)
            q=stop(Y)
            if not q:continue
            end=True
            t=base3(X,depth-1)
            if t:return [L,u,t,q]
            break
        if end:break

def right3(S,lim=0):
 if r:=base3(S):return r
 if lim and price(S)<=lim and numeric(S,lim):return 'num'

def skip4(S):
 a,b,A,B,C,f,H=S
 if b<15 or C>0:return
 if len(H)>1 or (H and H[0][0]!=twins(4,b+1)[0]):return
 h=H[0][1] if H else 0
 K=comb(b+4,4)-weight(S)+f
 z=step(b,A,B,h,K)
 if z:
    i,j,t=z
    u=[i,j,0,t,0]
    L=[b+3]*len(H)
    X,Y=cut(S,u,L)
    if r:=stop(Y):
        return L,u,X,r
def prev(S):
 a,b,t,s,c,f,H=S
 if not H:return [()]
 E=[tuple(2 if not fits(a,b,g) else 0 for g,k in H),tuple(b+3 for g,k in H)]
 return list(dict.fromkeys(E))
def cand(S,L):
 a,b,A,B,c,f,H=S;assert a==4 and c==0
 R,D,K=intervals(S,L)
 if R<0:return []
 ans=[];seen=set()
 # R-K <= D*i + b*j -x <= R
 for j0 in dict.fromkeys([0,B//3,B//2,B*2//3,B,max(0,B-9*b),B//5,*[k*B//10 for k in range(1,10)]]):
    for u in (0,K,K//2):
        i0=min(A,max(0,(R-u-b*j0+j0//2+D//2)//D))
        for i in [i0,i0+1,i0-1]:
            if i<0 or i>A:continue
            r=R-D*i
            if r<0:continue
            j1=min(B,2*r//(2*b-1))
            for j in [j1, min(j1,(r-K+b-1)//b)]:
                if j<0:continue
                umin=max(0,b*j-r);umax=min(j//2,b*j+K-r)
                if umin>umax:continue
                for x in (umax,umin):
                    z=(i,j,0,x,0)
                    if z in seen:continue
                    seen.add(z)
                    score=(int(B-j<9*b),max(0,(3*b+1)*(i+j-x)-comb(b+3,3)),j-2*x,abs((B-j+i)-11*b),-x)
                    ans.append((score,z))
 return sorted(ans)
def sol4(S,lim=1000,debug=False,force=False):
 if done:=stop(S):return done
 a,b,A,B,c,f,H=S
 if debug:print('L',S[:6],[(len(g),k,fits(a,b,g)) for g,k in H],weight(S),flush=True)
 if b<10 and numeric(S,lim):return 'num'
 if b<5:return ('failure',S)
 if not force and b>68 and not H:
    if data:=skip4(S):
        L,u,X,r=data
        return [L,u,sol4(X,lim,debug),r]
 for L in prev(S):
    options=cand(S,L)
    if not options:continue
    for T in (0,lim):
        for score,u in options[:40]:
            X,Y=cut(S,u,L)
            r=right3(Y,T)
            if not r:continue
            if debug:print('cut',L,u,'R',Y[:6],str(r)[:45],flush=True)
            return [L,u,sol4(X,lim,debug),r]
 if numeric(S,lim):return 'num'
 return ('failure',S)

def tree_end(t):
 while isinstance(t,list) and len(t)==4:t=t[2]
 return t

def try4(n,s,debug=False,take=1):
 for h,t,d in sorted(opts(n,s))[:(12 if (n,s) in {(136,25773),(172,52316)} else take)]:
    A,B,H,S,T=opening(4,n,s,d,t)
    if any(T[4:6]) or any(S[4:6]):continue
    tr=right3(complement(T),1100)
    tl=sol4(S,1100,debug)
    z=tree_end(tl)
    if z[0]=='failure':
        q=z[1]; msg=(q[:6],[(len(g),k) for g,k in q[6]])
    else:msg=str(z)
    if tr and z[0]!='failure':return 'ok',h,tl,tr,d,t
 return 'bad',h,(msg,bool(tr)),None,d,t

D=Path('certificates/middle4')
def filename4(n,s):
 return D/f'4_{n}_{s}.json'

def ordinary4():
 for n in range(27,235):
    m=comb(n,4)
    d=4*n-15
    for s in sorted({m//d,(m+d-1)//d}):yield n,s

if __name__=='__main__':
 D.mkdir(exist_ok=True,parents=True)
 failed=[]
 for n,s in ordinary4():
    verdict,h,z,r,j,t=try4(n,s)
    if verdict=='bad':
        failed.append((n,s))
        continue
    data=[j,z,['dual',r],t]
    filename4(n,s).write_text(json.dumps(data,separators=(',',':'))+'\n')
 print('Additional search needed:',failed)
